---
paths:
  - "**/*.lean"
---

# Lean coding conventions

<!-- START doctoc generated TOC please keep comment here to allow auto update -->
<!-- DON'T EDIT THIS SECTION, INSTEAD RE-RUN doctoc TO UPDATE -->

- [Authoritative upstream guides (mathlib)](#authoritative-upstream-guides-mathlib)
  - [Commit messages (from `commit.html`)](#commit-messages-from-commithtml)
  - [Coding style (see also mathlib's `style.html`)](#coding-style-see-also-mathlibs-stylehtml)
  - [Naming conventions (see also mathlib's `naming.html`)](#naming-conventions-see-also-mathlibs-naminghtml)
  - [Documentation (see also mathlib's `doc.html`)](#documentation-see-also-mathlibs-dochtml)
- [Authoritative upstream guides (CSLib)](#authoritative-upstream-guides-cslib)
- [Comment and docstring rules](#comment-and-docstring-rules)
- [Lean 4 module system](#lean-4-module-system)
- [Lake / build workflow](#lake--build-workflow)
- [Coding technique](#coding-technique)
  - [Constructive-only](#constructive-only)
  - [Proof guidelines](#proof-guidelines)
  - [Higher-order constructions](#higher-order-constructions)
  - [Recursion and induction through recursors](#recursion-and-induction-through-recursors)
  - [One step at a time](#one-step-at-a-time)
  - [Structure and typeclass patterns](#structure-and-typeclass-patterns)
- [Constructive-only Lean code](#constructive-only-lean-code)
- [sorry, admit, and underscores](#sorry-admit-and-underscores)
- [Literate modules](#literate-modules)
- [Verso manual modules (manual/)](#verso-manual-modules-manual)
- [Lean 4 skill workflows](#lean-4-skill-workflows)
- [`lean-lsp` MCP search and proof tools](#lean-lsp-mcp-search-and-proof-tools)

<!-- END doctoc generated TOC please keep comment here to allow auto update -->

Applies whenever a `.lean` file is open or being edited.

## Authoritative upstream guides (mathlib)

These are the binding upstream references for `Geb/Mathlib/`
content. Reviewers check our `Geb/Mathlib/` content for violations
against each:

- Contributing index:
  `https://leanprover-community.github.io/contribute/index.html`
- Commit messages:
  `https://leanprover-community.github.io/contribute/commit.html`
- Coding style:
  `https://leanprover-community.github.io/contribute/style.html`
- Naming conventions:
  `https://leanprover-community.github.io/contribute/naming.html`
- Documentation conventions:
  `https://leanprover-community.github.io/contribute/doc.html`

Bullet-point highlights extracted from each guide appear below.
The full guides supersede this digest; re-fetch and re-verify
at each review (the guides are subject to revision by the
leanprover-community).

### Commit messages (from `commit.html`)

The commit-message convention (format, the
`feat | fix | doc | style | refactor | test | chore | perf | ci`
type list, imperative present tense, no-capital/no-period subject,
and documented footers) is stated once in
`docs/rules/ci-and-workflow.md` § Commit-message convention; it
binds every commit, not only `.lean` changes.

**Reviewer instruction**: scan every commit message on the
branch for indicative or
past-tense verbs ("Adds", "Carries", "Pins", "Creates", "Sets",
"Adopted"), capitalised first letters of subjects, trailing
periods, and out-of-list types; flag each occurrence.

### Coding style (see also mathlib's `style.html`)

- Indentation: 2 spaces; no tabs.
- Line length: 100 characters maximum (matches mathlib's
  `mathlibStandardSet` linter setting).
- One declaration per line; no semicolons separating
  declarations.
- Use Unicode notation where mathlib does (e.g., `∀`, `∃`, `→`,
  `↦`, `⟨ ⟩`, `≤`, `≥`, `≠`, `∈`, `⊆`).
- `pp.unicode.fun = true` is set project-wide in
  `lakefile.toml`.
- `autoImplicit = false` and `relaxedAutoImplicit = false` are
  set; declare every variable explicitly.
- Section / namespace structure: open and close namespaces
  explicitly; do not mix `namespace X` blocks with content
  outside them in the same file.
- Anonymous constructors `⟨ ... ⟩` and structure projections
  `.x` are preferred where unambiguous.
- Copyright header per mathlib's style guide:
  `Copyright (c) <year> <author names>. All rights reserved.`,
  the Apache-2.0 license line, and
  `Authors: <comma-separated names>`. Contributor names appear
  here in mathlib's named-author form; see
  CONTRIBUTING.md § Style and references for the scoped
  exception to the generic-user-reference rule.

**Reviewer instruction**: scan our `.lean` files
for indentation drift, lines exceeding 100 characters,
multi-declaration lines, ASCII forms where mathlib uses Unicode,
and namespace/section nesting violations.

### Naming conventions (see also mathlib's `naming.html`)

- `UpperCamelCase` for names denoting `Prop`s or `Type`s:
  `structure`, `class`, `inductive`, type-class arguments,
  Sort-valued constants, and `def`s returning a `Prop` or
  `Type` (e.g. predicates). Functions are named as their
  return values.
- `snake_case` for the names of proof terms
  (`theorem` / `lemma`).
- `lowerCamelCase` for terms of other types: `def`s returning
  values, `example`s, variables, anonymous constructors, and
  tactic names. An explicitly named `instance` is a term of its
  class and follows the same rules (`snake_case` when the class
  is `Prop`-valued).
- Compound names follow the pattern
  `<subject>_<verb>_<object>` or `<verb>_<subject>` for
  theorems (e.g., `add_comm`, `mul_assoc`,
  `Nat.succ_lt_succ`).
- Theorem names stating an equivalence use the infix `_iff_`
  (`even_iff_two_dvd`).
- Do not include the namespace in the declaration body's
  identifiers; rely on `namespace` to scope.
- Discharging operator: `_left`, `_right`, `_self`, `_of_…`,
  `_iff_…` follow specific positional conventions; check the
  upstream guide for the full table before naming.

**Reviewer instruction**: scan our `.lean` files
for ALL_CAPS or `snake_case` identifiers, namespace prefixes
inside declarations, and non-standard operator suffixes; flag
each occurrence with a pointer to the upstream rule.

### Documentation (see also mathlib's `doc.html`)

- `/-! … -/` module docstring is mandatory after imports;
  required sections (in order), each present when it has
  content and omitted (never a placeholder) when vacuous:
  `# Title`, brief summary, `## Main definitions`,
  `## Main statements`, `## Notation`,
  `## Implementation notes`, `## References`, and `## Tags`.
  `## Tags` is mandatory for modules with substantive content
  (index stubs omit it) and lists only keywords for the
  module's major theme — universal properties of the file's
  development, nothing transient. The section mandates are
  deliberate local strengthenings of mathlib's doc guide,
  which marks `## Main definitions` and `## Main statements`
  optional.
- `/-- … -/` declaration docstring is mandatory for every
  `def`, `structure`, `class`, `instance`, every field of a
  `structure`/`class`, and every theorem of public interest.
- Markdown is supported in docstrings; LaTeX via `$…$` (inline)
  and `$$…$$` (display). A literate module (§ Literate modules)
  writes checked Verso markup instead, which extraction converts to
  this Markdown.
- Cross-references use `` `Foo.bar` `` for identifiers;
  doc-gen4 renders them as links. In a literate module they are
  ``{name}`Foo.bar` ``, checked at elaboration.
- Literature citations reference a key in `docs/references.bib`
  in `[Key]` form, which a literate module writes as
  ``{citeKey}`Key` `` (§ Literate modules); the `## References`
  section lists the cited keys. The bibliographic detail lives
  only in the `.bib`.
- No development-history references in docstrings (e.g.,
  "previously did X"); history is for commit logs.
- No counts of a population the module keeps adding to (e.g.
  "of the module's 54 theorems, 13 depend on no axioms"); the
  next declaration falsifies the count. State the property the
  population has instead. `docs/` entries describing a module
  follow the same rule; see
  [docs/rules/markdown-writing.md](markdown-writing.md)
  § Prose style.

**Reviewer instruction**: scan our `.lean` files
for missing module/declaration docstrings, missing required
sections in module docstrings, history-references inside
docstrings, occurrence counts, and post-hoc axiom-celebration.

## Authoritative upstream guides (CSLib)

These are the binding upstream references for `Geb/Cslib/`
content. Reviewers check our `Geb/Cslib/` content against the
contribution guide:

- Contribution guide:
  `https://github.com/leanprover/cslib/blob/main/CONTRIBUTING.md`

CSLib generally follows mathlib's style and documentation
conventions; verify CSLib-targeted code against the mathlib
guides above as well. CSLib-specific constraints (mandatory
`Cslib.Init` import, notation locality, `lake shake` minimised
imports, stronger reuse principle, narrower PR-title types,
pre-coordination on Zulip for major work) live in
`docs/rules/upstream-eligible.md` § CSLib-specific
constraints.

## Comment and docstring rules

Local docstring rules. These are deliberate strengthenings of
mathlib's doc guide (which requires docstrings only for
definitions and major theorems) and bind as written:

- The `/-! … -/` module docstring is mandatory after imports,
  with the section list and non-vacuous reading stated in
  § Documentation above.
- Every new module is literate: its docstrings are checked Verso
  markup that renders as a manual page (§ Literate modules). The
  rules below apply to that markup as they do to Markdown.
- `/-- … -/` docstrings are mandatory for every `def`,
  `structure`, `class`, and `instance`, every field of a
  `structure`/`class`, and every theorem of public interest.
- Markdown and LaTeX as in § Documentation; no
  development-history references.
- **Empty lines inside declarations are lint-discouraged**; use a
  brief comment (`-- ...`) as a structural separator if needed.

## Lean 4 module system

Every `.lean` file declares itself as a module using the `module`
keyword after the copyright block. Imports re-exported to
downstream users (typically the case for index/umbrella files
and for content needed by callers of this module) use
`public import`; imports whose contents are used only internally
use plain `import`.

A `#guard` whose wrapper calls a non-`meta` declaration from another
module of this package fails at evaluation rather than at
elaboration: `#guard` runs its argument in the interpreter, and the
IR of a non-`meta` declaration is not available to meta code across a
module boundary. The repair is a `public meta import` of the module
under test beside the ordinary `public import` of the same module.
The LSP is not an oracle for this — the file reports no diagnostics
and `#eval` returns a value — so a `#guard` claim is settled by
`lake build` alone.

`#guard` belongs to test modules only. `linter.hashCommand`, a member
of `mathlibStandardSet`, rejects every `#`-command but
`#adaptation_note`, which keeps them out of library code where they
print output and slow elaboration. `lakefile.toml` disables that one
linter for the `GebTests` library alone, so a test may assert by
`#guard` — the only form available for a value that does not reduce in
the kernel — while `Geb` keeps the ban. mathlib draws the same line for
its own `MathlibTest`.

## Lake / build workflow

- Always use `lake build` and `lake test`. Avoid `lake clean`
  (it forces a full mathlib rebuild). Never use `lake env lean`
  (it fails to pick up options from `lakefile.toml` and produces
  spurious errors).
- In a fresh worktree, run `lake exe cache get` before the first
  `lake build` to pull mathlib's precompiled artifacts. Without
  this, lake falls back to building mathlib from source (hours of
  work).
- `lake shake` infers a module's required imports from the
  constants its olean references, so an import needed only for
  `#guard`'s interpreter-time evaluation, or only to resolve an
  instance for an anonymous `example`, leaves no such reference and
  is reported as removable. `-- shake: keep` on the import line is
  the sanctioned suppression for that case.
- A module that reads a file at elaboration by `include_str`
  registers no dependency on it, so Lake does not rebuild the module
  when the file alone changes. Such a file is covered by an input
  target (`input_file`, `input_dir`) that the module's library
  `needs` in `lakefile.toml`. The test modules reading the Geb
  sources under `bootstrap/` are held in libraries of their own, one
  for each group of sources, so that a change to a source rebuilds
  only the tests that read it and their importers.

## Coding technique

### Constructive-only

No `noncomputable`, save in a module admitted to
`GebMeta.classicalAllowedModules` whose definitions are built from a
noncomputable definition of an external Lean library. CSLib's
deterministic Turing machine is the case: CSLib selects its transition
function `Turing.MultiTapeTM.tr`, and so its step, by choice from a
transition relation, so a machine combinator, or any definition reading
a machine's transition, is noncomputable. Where a run must reduce, as in
a test, a machine built by `Turing.MultiTapeTM.ofTr` is evaluated
through the transition function it was built from
(`Turing.MultiTapeTM.stepOfTr`). Minimise `Classical`, accepting it only
when we can confirm that a mathlib concept that we are reusing
is responsible.

Avoid `Quotient.out` / `Quot.out`; both require `Classical.choice`.
Use the constructive `Quotient` / `Quot` API
(`mk` / `lift` / `ind` / `sound`) instead.

### Proof guidelines

- **First errors first.** When `lake build` reports multiple
  errors or warnings, fix the first one before later ones. Later
  errors may be caused by earlier ones, or fixes for them may
  depend on earlier fixes.
- **Underscores expose holes.** When you want to see the type of
  a goal you're working on, insert `_` (underscore). Building
  produces an "unsolved goals" error and prints the goal type.
- **`#check`** to inspect the type of an expression in-place.
- **One definition at a time.** When developing a new module,
  write one definition / function / theorem and get it completely
  working (no underscores, no `sorry`, clearly corresponding to
  its intended meaning) before moving to the next. Building a
  whole module at once produces compounding misconceptions.
- **Work both forwards and backwards.** Forward: how do the
  inputs / locals build toward the goal? Backward: what previous
  step would let us reach the goal? Often the easiest path is
  from both directions toward the middle.
- **One proof step at a time when stuck.** If a multi-step
  rewrite or compound tactic fails, decompose into single steps
  and re-check the goal at each. Recombine after each step works
  individually.
- **Factoring-out-lemmas technique.** When a proof gets stuck:
  identify a good intermediate goal — either a forward step you
  can prove, or a backward step that would let you reach the
  overall goal. Factor out two lemmas (current → intermediate,
  intermediate → overall) as `_` placeholders, dispatch the
  overall goal by transitivity to confirm they compose, then
  prove each lemma separately. Recurse if the lemmas themselves
  are still too large.
- **Stuck-and-ask template.** When unable to fill an underscore,
  making no progress, or not understanding what's wrong: pause
  and explain (1) what you're trying to accomplish, (2) what
  problems you're encountering, (3) what you've tried, (4) why
  you're stuck on a particular underscore. Don't silently abandon
  the task.

### Higher-order constructions

Be suspicious of piece-by-piece constructions. For example, when
constructing a functor, always seek a way to build it out of
compositions of existing functors and functorial operations on
functor categories rather than writing explicit object maps,
morphism maps, and functor-law proofs — higher-order operations
provide all of those at once. The same applies broadly: prefer
composition of established abstractions over hand-rolling. See
`docs/process.md` § Code is cost for the rationale.

### Recursion and induction through recursors

All recursion and induction is expressed through recursors — functions
taking non-recursive step functions as arguments, confining the recursion
to their own verified internals. This covers mathlib's recursors
(`WType.elim`, `WType.rec`), Lean's auto-generated ones (`casesOn`, `rec`,
`brecOn`), and recursors defined here by wrapping those (e.g. an induction
principle on a W-type subtype). Consequently:

- No `induction` / `induction'` tactics; drive a proof's recursion with an
  explicit recursor application, reserving `cases` / `casesOn` for
  non-recursive case analysis.
- No `def` that calls itself; no `termination_by` / well-founded
  self-recursion.
- No `structure` or `inductive` that contains an instance of itself.
  Self-reference is expressed as a W-type of the appropriate form
  (mathlib's `WType`, or the slice or presheaf W-types built here), so the
  recursion is carried by that type's recursor.

The purpose is to keep every datatype and every recursion expressed as a
polynomial functor and its recursor. So presented, a datatype participates
in the category of polynomial functors: it composes with the standard
combinators, it can be assembled à la carte, and every morphism between two
such datatypes takes one uniform form — a natural transformation of
polynomial functors. Explicit recursion forfeits this: a self-referential
datatype sits outside the framework, cannot reuse the shared combinators,
and forces bespoke, hand-written maps out of it. Keeping definitions
`noncomputable`-free (§ Constructive-only Lean code) is then a corollary,
since `WType.elim` folds are code-generatable.

### One step at a time

Definitions and proofs are written as small compositions, one
step at a time, so each intermediate step yields a reusable
component. See `docs/process.md` § Code is cost for the
rationale.

### Structure and typeclass patterns

- **`@[ext]` reflex.** Always add `@[ext]` to structure
  definitions (when it compiles) so extensionality lemmas
  auto-generate.
- **Standard derivations.** When defining a structure, derive
  `Inhabited` / `DecidableEq` / `Repr` where applicable.
- **`extends` is composition, not OO inheritance** — appropriate
  when a structure builds on another by adding fields. See
  [FP-in-Lean: Structures and Inheritance](https://leanprover.github.io/functional_programming_in_lean/functor-applicative-monad/inheritance.html).
- **Sigma-type pattern for dependent fields.** When a structure
  has later fields that depend on earlier ones, define an
  independent struct first, then a dependent struct, then
  combine via sigma type (preferably with `extends`). Allows
  operations on independent components separately.
- **Typeclass-instance pattern.** Define the interface as a
  structure with the typeclass's fields; define the typeclass
  with a single field containing an interface instance; functions
  taking / returning the typeclass have an interface-version that
  the typeclass-version wraps. Separates interface (mathematical
  object) from typeclass resolution (isolating resolution errors).
- **Factor out structure components into separate definitions.**
  Makes type signatures explicit.
- **Universe-polymorphic.** Make universe levels as polymorphic
  as compiles. A declaration's type should be maximally
  polymorphic while remaining readable and free of auto-bound
  (`u_1`-style) universe variables; the two bullets below cover
  the cases that violate this.
- **Ascribe a structure's result sort.** Lean synthesises a
  structure's universe field-by-field into a left-nested `max`
  (e.g. `Type (max (max (uA + 1) (uB + 1)) uD)`). An explicit
  result ascription replaces it with the written, flat form
  `Type (max (uA + 1) (uB + 1) uD)`. The ascription precedes
  `extends` in current syntax:
  `structure S (..) : Type .. extends P where`. A `def` result
  type elaborates flat already and needs no ascription.
- **Pin parent universes in `extends`.** `extends Parent dom`
  leaves the parent's remaining universe parameters
  unconstrained, so the elaborator auto-binds fresh `u_1`-style
  variables; `autoImplicit false` does not catch this, since the
  levels come from the parent's polymorphism, not an unbound
  identifier. Write `extends Parent.{uA, uB, uD} dom` to bind
  them to declared names. Explicit `.{..}` arguments elsewhere
  (`(F : Parent.{uA, uB} dom)`) never leak. Hover preserves
  declared names, so it reveals leaks that `#check` (which
  renames every level to `u_N`) hides.
- **Check for unused `universe` / `variable` declarations** after
  editing files that introduce or modify them; remove unused
  ones.
- **Non-negotiable interfaces for formalising pre-existing objects**:
  When formalising a specific mathematical object, the
  interface (objects, primitive constructors, generators) is
  fixed by the external mathematical source. Implementation
  strategies (proof techniques, auxiliary inductives, named
  composites) may change freely; weakening the interface of
  a standard mathematical concept to ease implementation is
  always wrong.
- **Compositional tests.** Where possible, calculate one value
  per test, assert it matches the expectation, return the value
  for reuse in other tests. Reduces duplication; chains tests
  together.
- **Register a `Prop` class where something consumes it.** Redundant
  registrations are harmless by proof irrelevance, but that is not a reason
  to make them; a second resolution route to an unconsumed `Prop` is code
  without a return.

## Constructive-only Lean code

- No `noncomputable`, save as § Constructive-only admits.
- Minimise `Classical`; flag/justify each invocation in our own
  code.
- The `GebMeta.detectNonstandardAxiom` `@[env_linter]` fails
  `lake lint` when any `Geb` or `GebTests` declaration
  depends on an axiom outside its permitted set. The permitted set is
  `{propext, Quot.sound}` by default; declarations defined in the
  exact modules listed in `GebMeta.classicalAllowedModules`
  additionally permit `Classical.choice` (and only
  `Classical.choice`). The allowlist exists so that a module
  relating our concepts to a `Classical.choice`-dependent concept
  of an external Lean library — mathlib's category theory (e.g.
  `Over`), CSLib's Turing machines — can do so while the
  constructive core stays strict. Axiom collection does not descend
  into the constants listed in `GebMeta.upstreamChoiceRoots`: upstream
  constants whose `Classical.choice` dependency is confined to proof
  terms, or selects the unique element of a type proved to have at
  most one (`WellFounded.fixF`, through which every definition by
  well-founded recursion is defined), each listed with the
  verification that admits it and removed once the upstream
  definition or proof is constructive. In the loading mode `native`,
  every declaration also permits the axioms of the modules in `GebMeta.loadingAxiomModules`,
  the loading of the programs whose agreement with Lean is proved
  (`docs/rules/ci-and-workflow.md` § Loading modes), and in either
  mode the axioms of the modules in `GebMeta.evaluationAxiomModules`,
  the checks of the developments certificates store, which Lean's
  evaluator decided (§ Certificates there).
  It runs in CI and the pre-push checklist;
  `scripts/tests/test-axiom-linter.sh` smoke-tests it.

The rules below govern keeping a module choice-free. Where a rule rests
on an axiom measurement, that measurement was taken at v4.33.0-rc1 unless
the rule says otherwise.

- **Measure monomorphically, in the consuming closure.** Take an axiom
  measurement from a monomorphic declaration at the instances used, and in
  the import closure of the module that will use them. `#print axioms` on a
  polymorphic constant reports that constant and no instantiation of it,
  and instance search selects different instances in different closures, so
  a measurement taken narrowly can be the opposite of the one that binds.
- **Name the term where two routes inhabit one class.** Where only one of
  them is choice-free, name it rather than leaving instance search to
  select; where the only instance in scope is choice-dependent, supply one.
- **Split modules by what can be stated choice-free.** Constructions and
  the content of their universal properties go in modules choice-free over
  the underlying data; mathlib structures and `Prop` instances go in a
  wrapper whose fields are those terms. Admit to
  `GebMeta.classicalAllowedModules` only a module with no choice-free
  content of its own left to state: such a wrapper, whose content is
  packaging, or a module whose subject is the correspondence between a
  concept developed here and a concept of an external Lean library —
  Batteries, mathlib, CSLib — that itself uses `Classical.choice`; their
  `GebTests` parallels; and the linter's own test fixture. A module with
  choice-free content of its own is held to the strict set. A wrapper may
  carry content where that content cannot be stated choice-free.
- **Bound `Fin` and `Nat` arithmetic by `omega` or by cases.** Establish a
  bound over individually named hypotheses, or by case analysis, rather
  than by the single lemma that states it: the choice-dependent and
  choice-free lemmas of `Nat`'s division and order API interleave under no
  separating convention, and neither the name nor the namespace separates
  them.
- **Split a conjunction before `omega`.** With mathlib imported, `omega`
  closing a goal of the form `A ∧ B` depends on `Classical.choice`, while
  the same call on each conjunct alone does not, over `Nat` and over `Int`
  with `Nat` casts alike; the goal's shape, not its arithmetic, decides
  the measurement. Write `constructor <;> omega` or `⟨by omega, by omega⟩`
  rather than a single `omega` on the conjunction. Measured at
  v4.34.0-rc2.
- **Eliminate a `Fin n` by `match`, not `fin_cases`.** `fin_cases` on a
  `Fin n` hypothesis depends on `Classical.choice`. A `match` with one arm
  per numeral, `match k with | 0 => .. | 1 => ..`, does not, and neither
  does a lemma stating the eliminator once, `∀ i : Fin n, P i` from the
  `n` instances `P 0`, .., `P (n - 1)`, proved by that `match` and applied
  with `refine` and an explicit motive `(P := fun i ↦ ..)`. The same
  applies to a `Fin n`-indexed family of tapes or components whose
  members a proof treats one at a time. Measured at v4.34.0-rc2.
- **Transport a dependent codomain with `Equiv.piCongrRight`; state domain
  transport yourself.** `Equiv`'s combinators divide by which side of the
  arrow they move: `Equiv.arrowCongr`, `Equiv.arrowCongr'`,
  `Equiv.piCongrLeft`, `Equiv.piCongrLeft'` and `Equiv.piCongr` all depend
  on `Classical.choice`, while `Equiv.piCongrRight` and `Equiv.curry` do
  not. `Equiv.arrowCongr` moves the codomain too, so it is not the
  choice-free codomain route; name `Equiv.piCongrRight`. For the domain, a
  choice-free module supplies its own, as
  `Geb/Mathlib/Logic/Equiv/Basic.lean` does.
- **Pin `LawfulBEq (Fin n)` where the closure reaches mathlib's `Fin`
  order API.** Instance search there selects `Std.LawfulBEqOrd.lawfulBEq`,
  which is choice-dependent at `Fin n`, and every operation stated over the
  class inherits that, `decide (j ∈ l)` at `List (Fin n)` among them. Pin
  the instance to the construction over the `DecidableEq`-derived `BEq`.
  This is the name-the-term rule one level down, stated separately because
  the closure-dependence makes a narrow measurement report clean.
- **Re-measure at every toolchain bump.** A lemma's axioms follow its
  proof, so each measurement above is re-taken when the pin moves rather
  than assumed to persist.

`Geb/Mathlib/Data/Vector/OfFn.lean`'s docstring states which lemmas of the
`Vector.ofFn` family a choice-free module may not use, and why a bare
`simp` or `grind` reaches them. Where that restriction is violated in a
module held to the standard axiom set, nothing errors at elaboration and
`lake lint` catches it. In an allowlisted module `lake lint` does not:
`GebMeta.detectNonstandardAxiom` permits `Classical.choice` there outright,
so the restriction is enforced only by grep and by review.

## sorry, admit, and underscores

- **`sorry`** is permitted between commits as a stand-in while
  working with a development tool that requires placeholders
  during proof development (e.g., the `lean4` skill's `autoprove`
  workflow). It is never
  permitted in committed code.
- **`admit`** is never permitted, not even between commits.
  Use `sorry` (audited as above) when a placeholder is needed.
- When no tool specifically requires `sorry` and we just need
  a placeholder for an unfilled term or hypothesis, use an
  underscore (`_`). Underscores are considered errors by elaboration,
  highlighting what is missing.

## Literate modules

Every new module of the `Geb` library is literate:
an ordinary Lean module whose docstrings Verso's literate pipeline
renders as a manual page, the module docstring as the page's prose and
each declaration docstring as prose beside its highlighted code. The
same sources compile into the library, are linted, tested and shaken as
any module is, and feed doc-gen4's API reference. Whether a module is
also linked into the manual (`manual/`) is a separate choice made
chapter by chapter (§ Verso manual modules); readiness is not.
Rendering the literate site (`scripts/literate.sh build`,
`literate.toml`) renders every module of the library and so checks
the readiness of each. Existing modules written before this rule keep
their Markdown docstrings; they render too, and are not converted.

- A module docstring is the prose of the module's page, with the
  sections § Documentation requires. Declaration docstrings render as
  prose text rather than inside code boxes, which is what
  `docstrings_as_text = true` in `literate.toml` selects for the
  literate site; the manual renders them the same way.
- Docstrings are checked Verso markup rather than Markdown, under the
  `doc.verso` option: a header is a `#` line and a checked reference to
  a constant is written ``{name}`Foo` ``. Verso opens a list on `*`,
  `-` or `+` alike. A citation is written ``{citeKey}`Key` ``: the
  role, defined in `GebMeta`, resolves the key in `docs/references.bib`
  at elaboration, failing on an unknown key, and renders as the key in
  brackets with the formatted entry disclosed on click, in the
  literate site and the manual alike; doc-gen4 shows the key alone. It
  is not mathlib's role `{cite "Key"}[text]`
  (`Mathlib.Util.VersoRoles`), which every mathlib import brings into
  scope: that one takes the text to render, reports an unknown key as
  a warning, and is not converted by extraction. A
  module using it carries `meta import GebMeta`, annotated
  `-- shake: keep`, since the role runs at elaboration and leaves no
  constant reference for `lake shake` to see. Any other literal
  bracket is escaped, `\[` and `\]`, the `[text]` form being
  reserved for links. A module sets the option itself, by a
  `set_option doc.verso true` line after the imports, followed by an
  empty line and the module docstring, so that the module docstring
  and every declaration docstring parse as Verso. mathlib's
  header linter (`linter.style.header`) requires the module docstring
  to be the first command after the imports and any `set_option`
  command for a `doc.verso` option, and rejects a `set_option … in`
  prefix on it, so this form is the one it admits, and the one
  mathlib's own modules take; the extracted file does not carry the
  line (§ Extraction below). The option is compile-time, so a
  consumer compiling the same file without it renders the markup
  literally, which is why extraction converts it.
- Every code span carries a role: `{citeKey}` for a bibliography key,
  `{name}` for a constant that must resolve, `{option}` for a Lean
  option, `{lit}` for anything else.
  A span with no role warns (`doc.verso.suggestions`, which defaults
  on), and the package's `warningAsError` makes the warning an error.
- A `{name}` role resolves at elaboration, as an identifier at that
  point of the file does, so it cannot name a constant the same module
  declares later. Use `{lit}` for a same-module name declared later
  and `{name}` for one declared earlier or imported.
- Literate sources are ordinary Lean files: no `#doc`, no Verso
  imports, no Verso commands. `linter.hashCommand` stays enabled for
  them, the `module` discipline applies unchanged, and building the
  library compiles no Verso. Verso compiles only when a site or the
  manual is rendered.
- The two pipelines do not render the same amount. The literate site
  and the manual render module and declaration docstrings both; the
  pinned doc-gen4 renders declaration docstrings, converted to
  Markdown, and drops the module docstring of a `doc.verso` module
  (`TODO.md` § Triggers). Write for the literate rendering, which is
  the module's own presentation, and expect the API reference to carry
  the declarations alone until the pin moves.
- Verso role markup in a docstring records no use of a constant of
  Lean core's `Lean.DocString.Syntax`, so a literate module imports
  nothing for it, and `lake shake` reports such an import as
  removable. Every upstream-eligible location admits the import
  (`docs/rules/upstream-eligible.md` § Subtree import rules).
- mathlib's linters reach every library, this one included, through the
  package's `moreLeanArgs` in `lakefile.toml` rather than through Lake's
  `leanOptions`. Verso's literate module facet re-serialises a module's
  `leanOptions` as `-D` arguments to an executable whose parser rejects a
  name it does not register and does not honour the `weak.` prefix, and it
  parses them before loading the module, so a mathlib linter option among
  the `leanOptions` fails the render whatever the module imports.
  `moreLeanArgs` reach `lean` alone, which honours `weak.`; the same
  settings are repeated in `moreServerOptions` for the language server. A
  Lake `leanOptions` entry therefore holds only an option Lean core
  registers.
- Extraction. `scripts/extract-pr.sh` converts a module to the
  Markdown form upstream expects: inside a docstring, a `{citeKey}` role
  becomes the bare `[Key]` form, any other role's code span becomes a
  bare code span, and an escaped bracket becomes the bare bracket;
  outside any docstring, a `set_option doc.verso true` line, with or
  without `in`, and the `Lean.DocString.Syntax` and `GebMeta`
  imports are deleted. It
  converts exactly the four roles named above. Lean core registers others,
  `{lean}` and `{tactic}` among them; using one here means adding its
  name to that script's `role_strip`, or it ships as literal braces.
- The axiom linter (`GebMeta.detectNonstandardAxiom`) and
  `GebMeta.classicalAllowedModules` apply to a literate module as to
  any other, whichever library it is in, the `GebManual` library
  included (§ Verso manual modules).

## Verso manual modules (manual/)

- A chapter includes a literate module (§ Literate modules) with
  `{includeLiterate "." Mod.Name "Title" (level := n)}`, which
  renders the module's page as a section of the chapter at heading
  level `n`. Any module of any library of the package can be included:
  the command runs `lake query +Mod.Name:literate` in a subprocess and
  reads the JSON it names, so the chapter need not import the module,
  and does import it only when it also refers to its constants with
  `{name}`. A module that has not been included is still rendered by
  the literate site, so inclusion is a matter of the manual's
  narrative, not of the module's readiness.
- The `GebManual` umbrella imports `GebMeta`, so
  `lake exe batteries/runLinter GebManual` runs the axiom linter over the
  manual. The document object a `#doc` elaborates, and a bibliography entry, depend
  on `Classical.choice` through Verso's own definitions, so every module
  holding one is listed in `GebMeta.classicalAllowedModules`, chapter by
  chapter, as is `GebManual.BibTeX`, elaboration code whose monads
  depend on it; a
  literate module kept under `manual/` and included by a chapter is
  held to the strict set like any other.
- Bibliography entries are generated: `bibliography_entries`
  (`GebManual.BibTeX`), invoked by `GebManual.Bibliography`, declares
  one `Citable` per entry of `docs/references.bib`, named by its key,
  UpperCamelCase as the keys are, so a chapter cites with
  `{citep Key}[]` and nothing is transcribed by hand. Verso's manual
  genre defines four citable kinds, article, in-proceedings, thesis
  and arXiv; an entry of another kind is declared as an article whose
  journal is its publisher, institution or `howpublished` field. The
  file is read by `GebMeta.loadBibliography`, which the `{citeKey}`
  docstring role shares.
- `manual/Main.lean` alone does not declare `module`: under the
  module system its `main` compiles private and the executable
  fails to link (`ld.lld: error: undefined symbol: main`).
- Under `module` form, `Bibliography.lean` needs a plain `import
  Verso.Doc.Concrete.InlineString` (the `inlines!` macro is not
  re-exported through `VersoManual`) and its bibliography entries
  are `public def`s (a module-private `def` cannot be a `{citep}`
  target from another module).
- The `def`s `#doc` elaborates carry no docstrings and are
  exempted from `docBlame` in `scripts/nolints.json`: the document
  constant of each chapter, and the definition Verso adds for each
  top-level block of the chapter,
  `«the canonical document object name».block.n`, where `n` is the
  block's index among the chapter's blocks. The linter prints the
  name of such a definition with the index in superscript
  (`block✝ⁿ⁻⁰`). An edit that changes which indices of a chapter
  name definitions is followed by the same change to the chapter's
  entries (`TODO.md` § Triggers, Verso's block definitions under
  `docBlame`). The manual
  library's `moreLeanArgs` disable `linter.hashCommand` (`#doc` is
  the document syntax), `linter.style.emptyLine` (an empty line
  separates a document's blocks) and `linter.longDeclaration` (a
  block of prose is a command with no bound on its length), and widen
  `verso.code.warnLineLength` to 100.

## Lean 4 skill workflows

Where the `lean4` skill (from `lean4-skills`) is installed, it
provides named workflows for the recurring Lean development
activities. Select by activity. The conditional reading of
[AGENTS.md](../../AGENTS.md) § Skills and MCP servers applies to
this section and the next.

| Activity | Workflow | When |
| --- | --- | --- |
| Drafting from informal math | `draft`, `formalize`, `autoformalize` | Try `autoformalize` early |
| Proving a stated lemma | `prove`, `autoprove` | Try `autoprove` when stuck |
| Suspecting a statement is false | `disprove` | Before abandoning a goal as unprovable |
| Polishing a proof | `golf` | Post-process before commit |
| Refactoring existing Lean code | `refactor` | During refactors |
| Pre-commit Lean review | `review` | Before any Lean commit |
| Exploring mathlib | `learn` | As needed |
| Diagnosis | `diagnose` | As needed |
| Save progress | `checkpoint` | At milestones |

**Invocation form is host-dependent.** A harness that installs the
skill as a plugin exposes the workflows as commands
(`lean4:prove`, `lean4:autoprove`, etc.); one that loads the skill
alone takes them in natural language ("run the guided `prove`
workflow on `Foo.lean:42`"). The underlying cycle engine and
outputs are the same; only the surface syntax differs. The table
is indicative: list the commands the installed version provides
before selecting one, as [AGENTS.md](../../AGENTS.md) § Skills and
MCP servers directs for every skill.

## `lean-lsp` MCP search and proof tools

Where the `lean-lsp` MCP server is installed, it exposes these
search and proof tools. Select by question.

| Need | Tool |
| --- | --- |
| Does a declaration exist locally? | `lean_local_search` |
| A lemma stating X (natural language) | `lean_leansearch` |
| A lemma matching a type pattern | `lean_loogle` |
| The Lean name for a concept | `lean_leanfinder` |
| Lemmas that close the current goal | `lean_state_search` |
| Premises to feed `simp` / `aesop` | `lean_hammer_premise` |
| Minimise a goal's hypotheses | `lean_minimal_hypotheses` |
| Test tactics without editing the file | `lean_multi_attempt` |
| Profile a proof's tactic hotspots | `lean_profile_proof` |

The natural-language and pattern search tools are rate-limited;
prefer `lean_local_search` first, then verify any found name with
`lean_hover_info`.
