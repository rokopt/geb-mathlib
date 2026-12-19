/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import VersoManual
public import GebManual.Bibliography
import Geb.Prototypes.Bootstrap
import Geb.Prototypes.Kernel
import Geb.Prototypes.Affine
import Geb.Prototypes.InteractionNet
import Geb.Prototypes.GoedelT
import Geb.Prototypes.Definition
import Geb.Prototypes.FreeTopos
import Geb.Prototypes.PartialHorn
import Geb.Prototypes.Computability.Triage.Simulation
import GebHost.Typing

/-! # Bootstrap chapter

The design record for bootstrapping Geb: the decisions that fix the
seed, a survey of how other languages and proof checkers bootstrap,
the plan, each of its parts with an executable acceptance condition,
and the statement of what self-compilation establishes.
-/

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Bootstrapping Geb" =>

The aim is an implementation of Geb written in Geb and compiled by
Geb, with a small, fixed seed in one host language, Lean; a seed in a
second host language follows the bootstrap. The seed consists of the
representation of
values, a kernel language with its type checker and evaluator, a
loader for a canonical serialized form, and byte input and output.
Everything else, the reader, the elaborator, the compiler, the
libraries and eventually the proof checker, is Geb code, which the
seed runs until the compiler written in Geb reproduces itself.

This chapter records a road map of the bootstrap and of the work
that follows it, the decisions that fix the seed, a survey of
how other languages and proof checkers bootstrap, and the plan, each
of whose sections ends with an executable acceptance condition.
The
optimized representation that the chapter on value representation
designs is not a prerequisite: the seed uses the plain representation,
and the optimized one is written later in Geb. Nothing in this chapter
asserts that a component exists unless it names the Lean declaration or
file that implements it.

# Road map

The bootstrap ends when a developer can write the rest of Geb in Geb:
when the logic, the computation and the compilers exist on the first
host, Lean, and the language suffices to write the rest of Geb's
programs and proofs in it, with a complete development process for Geb
implemented in Lean and for Geb implemented in Geb. The bootstrap has
that one host: a second host, the machines other than Lean's with their
compilation targets, and the typing that serves those machines follow
it. Most of what the repository formalizes in Lean is then
written in Geb and is not part of the bootstrap. The road map therefore
has two parts: the bootstrap, whose end point is stated first, and the
work that follows it.

{ref "downstream-authoring"}[A Geb library and its downstream application]
gives the order of work for developing in Geb on the Lean host. The
bootstrap inventory that follows gives the dependencies of the full
bootstrap and the state of each item (complete, in progress, ready,
waiting or deferred).

## The bootstrap's end point

* Computation. Geb's implementation, the reader, the expansion, the
  type checker and the compilers, is written in Geb and compiled by Geb,
  with the host code reduced to the seed, and every compiler reproduces
  itself (the section on what self-compilation establishes). Complete.
* Host. The kernel runs on one host, Lean, where the seed and the
  backend emitting Lean are, and a machine is addressed through one
  interface, the inhabitation of a type
  ({ref "choice-of-machine"}[The choice of machine]). Complete. A second
  host, the machines specialized behind that interface and the
  compilation targets other than Lean follow the bootstrap
  ({ref "after-the-bootstrap"}[After the bootstrap]).
* Logic. One checker, proved sound in Lean and written again in Geb,
  the checker written in Geb proved in Lean to agree with it, and a
  prover in Geb whose tactics construct its derivations: the
  metalogic's, the free topos with the natural numbers, list and
  rose-tree objects, presented as the initial model of one partial Horn
  theory, whose developments mix the Mitchell–Bénabou language's
  derivations with the combinators' certificates ({ref "logic"}[The
  logic]). Kernel
  programs are reasoned about through their translation into the
  language, sound by a theorem in Lean. Complete: the checker and the
  translation are constructed in Lean and proved sound, the proofs
  about the compiler's components are made in the language, and the
  checker, the translation, the prover, its tactics and the combinator
  prover are written in Geb and proved in Lean to agree with their Lean
  prototypes; the two stronger checkers the bootstrap requires, the
  checker with a step of conversion and the checker of holes in proofs,
  are admitted beside the checker written in Geb by proofs in Lean.
  The checker of Gödel's T, the equational theory of the kernel's terms,
  constructed and written in Geb first, is retired: equations between
  kernel programs are proved in the metalogic
  ({ref "functional-relations"}[Functional relations and the checker of
  Gödel's T]).
* Extension. A program is extended by definitions whose identity
  survives edits, and the datatype language is complete enough to write
  the rest of Geb in, with diagnostics that name what fails. In
  progress. Closed bundles, content identity, datatype checking,
  modules with parameters, imports, exports, named telescopes and
  propositions as parameters, and definitions with type parameters of
  their own support writing library code, and the sections of the plan
  that state them are complete, their acceptance met, as are the steps
  of the downstream application
  ({ref "downstream-authoring"}[A Geb library and its downstream
  application]). The proofs the verification boundary requires are
  complete: the elaboration of modules written in Geb, with its tries,
  agrees with its Lean counterpart at every S-expression the reader
  writes, and so, composed with the reader, at every text; and the
  serializer written in Geb agrees with its Lean counterpart, and the
  reader of images retracts the writer, at every tree whose serialization
  has fewer than `2 ^ 64` bits
  ({ref "verification-boundary"}[The verification boundary]). The
  fillings of holes searched against specifications are complete
  ({ref "search-synthesis"}[Search and synthesis]). What else the
  further requirements leave follows the bootstrap: certificates in
  envelopes, the migration of quoted and stored values of code, atomic
  updates of several artifacts, reports of the exhaustion of case-split
  budgets, and richer navigation and prose in the literate pages
  ({ref "further-requirements"}[Further requirements],
  {ref "after-the-bootstrap"}[After the bootstrap]).

The end point is reached at a revision at which, besides, the workflow
`slow-checks.yml` passes and `scripts/proofs.sh`, run without kept
caches, proves every root of `bootstrap/proofs/` and replays its
certificate.

## A Geb library and its downstream application
%%%
tag := "downstream-authoring"
%%%

A library is written in Geb on the Lean host. `library/` supplies the
composition of functions, optional values and lists, each generic in its
types, byte strings and the datatypes of a program's requests to its host.
An application names the library's manifest as a layer of its own, imports
its modules, and writes a file's bytes followed by their reversal or copies
the file that an index names.
`examples/roundtrip/` assembles a library and client in separate layers
with a checked example, a theorem written in Geb and a record whose
certificate replays after relocation. The downstream application is maintained in
[geb-client-example](https://github.com/rokopt/geb-client-example/tree/f20f33648b79fa3310e7317ce5a14d4743505d41).
At that revision its submodule pins Geb at `9901ad0d`, and its manifest imports
`geb/library/library.manifest`. The client's `check.sh` compiles the byte-mirroring example,
proves the imported library theorem and the client's `mirror-pair` theorem, and replays
their certificate. It exercises file copying, transports and replays the proof from the
version-1 settings example, and checks that applying the migrated setting produces the
same bytes as applying the original. The numbered steps below are complete in the Geb
repository, and
{ref "downstream-order"}[The order of the remaining work] gives the
order of the work that proceeds alongside the client.

1. Complete. Assemble and share the first library. The library is
   `library/`: its manifest lists the sources of its modules (step 8),
   whose notes hold checked examples, and its proof documents hold its
   theorems, `Bytes.proofs.geb` one about a function of lists of trees,
   `Datatypes.proofs.geb` those stated over its datatypes and
   `Members.proofs.geb` those proved by cases on a member of a datatype.
   The client
   template `examples/client/` is the root of a repository whose Git
   submodule `geb/` pins the Geb and library revisions, the library being
   a directory of the Geb repository, and places the library's sources
   below the client's manifest, which names the library by its manifest
   (step 9). Its proof document imports the library's and is proved
   against the client's program. Its settings name the submodule as
   `geb.toolchainDirectory`; the extension contributes the saved-file
   tasks, which use the tools from that checkout. Prove Statements and
   the saved-file check share the workspace folder's proof cache. The extension's README
   documents the host executable targets beside the default `lake build`,
   which builds the Geb library. `scripts/tests/test-client.sh` checks
   the library, and the template outside the repository by its
   `check.sh`, which the template's own workflow runs on the same
   manifest. `scripts/tests/client-acceptance.sh` makes a client
   repository from the template, with a bare repository as its remote,
   and follows the template's README from a fresh clone: it builds the
   host executables and packages the Geb and patched Paredit extensions,
   which it installs in VS Code Insiders. There the tests of
   `editors/vscode/test/client.cjs` follow an import to its library
   definition, edit the module, compile the program, checking its
   examples, and prove and replay its theorems.
   A release of the host executables, built for each platform, with the
   library's sources and the editor extensions, made by the workflow
   `release.yml` at a tag, takes the place of the submodule for a client
   that changes neither the library nor a record: the client pins the
   archives by their digests, and `fetch-geb.sh` places the release at
   `geb/`, where the editor and `check.sh` run its executables, built, with
   no Lake (`scripts/tests/test-release.sh`). Step 10 publishes the
   first release.
2. Complete. Make a check take the time of what changed. Each stage's
   time is linear in the program: the elaboration of modules holds its
   names in tries, and the typing and the reading check each form
   against the declarations it mentions, found in tries, by the
   functions that search every declaration, whose definitions are
   unchanged ({ref "improvements"}[Improvements]). With a directory of
   kept states (`--cache DIRECTORY`) a manifest's program is compiled a
   layer at a time, the stages' states after each layer kept under the
   layers' texts and the compiler's identity (`GebHost/Layers.lean`), so
   that a client's check reads the state after the library's layer where
   it compiled a vendored copy, and compiles the layers that changed.
   The bundle is that of the layers' texts joined. When a layer first
   uses an earlier datatype's recognizer, the reader inserts it at its
   marker in the saved kernel forms and reads the forms again.
3. Complete. Report datatype errors and holes where they are written. A
   failure of the datatype language's typing is reported at the subterm
   whose type is not the one its form requires, with the two types before
   their erasure: for a branch returning `7` where the declared result is
   `Light`, the diagnostic selects `7` and names `Light` and `T`. A named
   hole in its place is reported with the type required of it and the
   variables bound around it, as are the holes of the definitions after
   it; a well-typed filling checks, and a definition with a hole does not.
   The report is an untrusted pass of the host over the form the expansion
   writes, each typing decision the compiled typing's
   (`GebHost/DatatypeTyping.lean`), and reaches the editor as the
   diagnostics of the check of a saved file. The obligations view reads
   these reports from open buffers ({ref "editing"}[Editing]).
4. Complete. Add polymorphic definitions, before the library's modules
   are written (the decision on polymorphic definitions). A definition, a
   function and a datatype's declaration take type parameters of their
   own, written after the name, `(defn (f A) …)`, and supplied where the
   name is used, `(f T x)`. A function is then used at several types in
   one scope with no import for each, a datatype's instances at equal
   arguments are one type across modules, and a composition at two types
   is one definition
   ({ref "polymorphic-definitions"}[Polymorphic definitions]). The
   program of `examples/polymorphic/` is the acceptance: its library
   layer, the shared library (step 8), declares optional values, lists
   and the composition of functions generic in their types; one module
   of its application layer
   uses the lists at the trees and at a datatype of its own, and the
   composition at two lists of types; and another returns an optional
   value that the first consumes at the same element type, neither
   exporting an instance (`scripts/tests/test-polymorphic.sh`). A
   definition inspecting the representation of an opaque parameter is
   rejected even if unused, at the term that inspects it. The uses write
   their type arguments, so module elaboration instantiates: the change
   is to `bootstrap/modules.geb`, a source of the compilers and of no
   program a development is about, and to the seed's reading,
   `Geb/Prototypes/Kernel/Modules.lean`. It regenerates the compiler's
   image and the Lean the compiler emits, and, the bundles of the
   existing sources being unchanged, no mirror, no image of a
   development's program and no certificate.
5. Complete. Run the client and give it filesystem requests on the Lean
   host. The requests are complete: a program is a step of type `T → T`
   from its start, with the protocol's version and its arguments, or from a
   state and a request's result, to its end with an exit status or to a
   request to read or write a file with the state to resume in, each a tree
   in the datatype language's representation
   (`Geb/Prototypes/Kernel/Requests.lean`). The host performs them, a
   missing file being a result the program receives
   (`geb-kernel interact`, `geb-author interact`). The acceptance program,
   `examples/requests/`, reads an index, reads the file whose path is its
   first line, writes a line of its own where that file is missing, and
   writes the output. The editor runs an entry of the selected program on
   a file (`geb-author run`) and with requests, in the program's workspace
   folder (`geb-author interact`). The protocol's datatypes are the
   library's module `Requests` (step 8), which the acceptance program
   imports and through which the client template issues its requests.
   Application arguments after the entry are passed through. The index
   example reads an index named `--cache` and writes the same bytes
   with the same status from a manifest or an image
   (`scripts/tests/test-requests.sh`). With target files of 1 KiB,
   64 KiB and 1 MiB, the image run took 0.04, 0.14 and 1.78 seconds
   and reached 81, 97 and 369 MiB of resident memory. The uncached
   manifest run took 0.12, 0.22 and 1.87 seconds and reached 87, 99
   and 373 MiB, medians of three runs on one Linux arm64 host.
   The requests are the read and the write of a whole file;
   requests to write to the standard output, to read the standard input
   and to list a directory are added with their first consumers, while
   the protocol's version is `0`. General
   step-bounded execution and resumption follow the bootstrap, with the
   second host ({ref "files-editions"}[Files, editions and the host
   boundary]).
6. Complete. Migrate the client and its first saved datatype value.
   `scripts/preserve.py`
   records the requests example, rechecks its examples after relocation, and compares
   its canonical documents, image and elaborated definitions. The Roundtrip record
   still replays its proof. In `examples/value-migration/` two pinned revisions of
   `Signal.Light` exchange its nullary constructors. The application reads the datatype
   identifier and encoding version before decoding the tag. The migration writes the
   same constructor in version 2. Both records check, the envelope theorem replays
   after transport, and the old and upgraded applications give the same output for
   each migrated value ({ref "first-authoring"}[Writing a first Geb development]).
   The client template saves a datatype of its own, `Settings.Order`, through the
   library of steps 5 and 8: the library's module `Saved` writes a value's encoding
   after the identifier of its datatype and the version of its encoding, and the
   requests of `Requests` write and read it. The template's previous revision, with
   the library at the revision it pins, and the setting it saved are kept under
   `examples/client-upgrade/`, pinned by SHA-256 in `SHA256SUMS`.
   `scripts/tests/test-client-upgrade.sh` records that revision, upgrades it to the
   template and the library of the checkout, transports its certificate and records
   the successor, and checks both records. The upgraded declaration places a
   constructor before the one the saved setting names, whose tag it takes, and
   `Upgrade.migrate` writes the saved order at the new version. The upgraded client
   refuses the original setting, and from the migrated setting writes the output the
   previous client writes from the original. The documents of the unchanged sources
   are unchanged, and the definitions whose content identifiers
   (`geb-defs --identities`) change are those the new constructor changes and those
   referring to them. The editor's acceptance (`editors/vscode/test/client.cjs`) saves,
   migrates and applies a setting through the extension.
7. Complete. Confine the checks that a change to a compiler runs to the
   programs it changes. A development about one of the bootstrap's
   programs, the evaluator's fundamental lemma and the datatype
   language's soundness among them, reads the program's definitions from
   the program's image ({name}`Geb.Kernel.definitionsOfHex`), committed
   as a generated module of `bootstrap/lean/GebMirror/Image/` that holds
   the image's bytes in hexadecimal, as the image of each layer of the
   metalogic's program is committed beside the layer's mirror
   (`bootstrap/lean/GebMirror/Metalogic/Load/`). `scripts/bootstrap.sh
   regen` writes each module from the program's manifest by the
   committed compiler, and `scripts/bootstrap.sh check` compares it with
   the image of the sources. Each program has a manifest of its own: the
   expansion's and that of the datatype language's soundness
   (`bootstrap/expansion.manifest`,
   `bootstrap/datatype-soundness.manifest`), and those of the statements
   of weakening, of substitution, of the expansion's identity and of the
   evaluator's fundamental lemma (`bootstrap/weakening-statement.manifest`,
   `substitution-statement.manifest`, `expansion-statement.manifest`,
   `normalization-statement.manifest`), the statements' definitions
   sources under `bootstrap/proofs/`. The developments' modules, the
   generator of the
   certificates, `geb-certify`, whose bytes key the searches
   (`docs/rules/ci-and-workflow.md` § Certificates), and the modules of
   `GebTests/Prototypes/FreeTopos/Certified/` import neither the stage
   tests (`GebTests/Prototypes/Stage0.lean`,
   `GebTests/Prototypes/Stage1.lean`) nor a module of a library that
   needs a compiler's source (`lakefile.toml`). A development so depends
   on its program's image and not on what compiles it: its theorems are
   about the program the image holds, which the check of the fixed
   points compares with the image of the sources. The test of the
   metalogic's loading
   (`GebTests/Prototypes/FreeTopos/Agreement/Load.lean`) compiles its
   program by the stage-0 compiler's source, and is rebuilt with the
   compilers. The acceptance holds in one run: after a definition that
   no source uses is added to `bootstrap/modules.geb`, and the image and
   the emitted Lean are regenerated (`scripts/bootstrap.sh regen`), the
   image and `bootstrap/lean/GebBoot.lean` differ, and no mirror and no
   module of `GebMirror/Image/` does; Lake finds the developments'
   modules, those of `Certified/` and `geb-certify` up to date
   (`lake build --no-build`), and neither the stage tests nor the test of
   the metalogic's loading; and the bytes of `geb-certify` are unchanged,
   and with them the inputs of the searches that `scripts/pre-push.sh`
   compares with those of its last passing run, so that it runs no
   search. Two further
   changes shorten the checks of a change that does alter such a program
   (step 12); {ref "measurements"}[The measurements] gives their times
   and memory. `scripts/certificates.sh check` starts the searches in
   the order of their times at its last passing run, the longest first,
   so that the longest search, which is listed among the last, does not
   end the run with the other workers idle: at four workers the run
   takes the time of the longest search, 129 minutes in one run, where
   the order of the list takes 169 in another, and by the times of
   either run the order takes 10 to 13 in 100 from it. The developments
   of the datatype language's
   soundness are read from their certificates in one module
   (`Certified/DatatypeDeclarations.lean`); each module that checks them
   imports it and no other check, the checks at structural recursion one
   module to a development, and one module composes the checks by
   validity (`Certified/DatatypeValid.lean`), so that Lake builds the
   checks at the same time. With every check to build, the test library
   builds in 41 minutes at four processes, where the modules importing
   one another in a chain build in 95; the longest check takes 30 of
   them. The processes of the checks reach 14.8 gigabytes of resident
   memory together, so on a host with less the evaluations run in turn
   under the lock of a file that the environment variable
   `GEB_EVALUATION_LOCK` names
   (`GebTests/Prototypes/ProgramCommand.lean`), which `ci.yml` sets for
   its build.
8. Complete. Write the library's modules in the forms of step 4. The
   modules `Functions`, `Optional` and `Lists` declare the composition of
   functions, optional values and lists, each generic in its types; the
   module `Bytes` declares byte strings; and the module `Requests` the
   path, failure, result, request, action and event types of file access
   (step 5), the constructors of each datatype in the protocol's order,
   with the bytes a read succeeds with. Each is a source of the library's
   own, named after its module, and none is a source of a program under
   `bootstrap/`, so that a change to a library module regenerates no
   artifact there. Step 12 applies these forms to the compiler sources,
   including `bootstrap/seq.geb`. A declaration's note
   holds examples, which a compile of the library or of a client checks.
   The library's first theorem is stated of a function of lists of trees,
   `Bytes.firstLine`. Its theorems over its datatypes are stated in the
   datatype language ({ref "typed-statements"}[Statements over the datatype
   language]): a generic declaration is compiled at the instances a
   program uses, which a library's theorem cannot assume of a client, so
   the terms of such a statement are compiled after the program a
   development is proved against, at the types they use the declaration
   at. The acceptance is that of step 4, at the
   library's modules: the program of `examples/polymorphic/` takes the
   library as its library layer (`scripts/tests/test-polymorphic.sh`).
   The program of `examples/requests/` imports the protocol types
   (`scripts/tests/test-requests.sh`). Each of the two names the
   library's manifest through a symbolic link to `library/` below its own
   directory, which a manifest's paths do not leave. The client template
   imports the library's modules: `Client.geb` uses the lists at the
   trees, and `Copy.geb` copies the file an index names by requests,
   writing a line of its own where that file is missing, and the
   template's `check.sh` runs it where the file exists and where it is
   missing (`scripts/tests/test-client.sh`). The manual renders a page
   for each module from its source, on which the library compiles, its
   examples are checked and its theorem is proved as the chapter builds
   ({ref "library"}[The Geb library],
   {ref "documentation"}[Documentation]).
9. Complete. Name a dependency by its manifest. The client template
   names `geb/library/library.manifest` as a layer. Adding a source to
   the library's manifest includes it in the client at that position.
   The submodule or release digests pin the revision.
   `scripts/tests/test-manifest.sh` compiles a client of two libraries
   and checks that a module declared by both is rejected, even with
   disjoint exports ({ref "files-editions"}[Files, editions and the
   host boundary]).
10. Complete. Give a client the tools without a build of them, and a
    description of the language. The host executables import the kernel's
    modules, which import mathlib, so that a client building them fetches
    mathlib's cache and, from an empty Lake directory, builds for an hour
    or more (`editors/vscode/README.md`). A release holds them built
    (step 1), and the first is the tag `v4.37.0-rc1`, the name of the
    Lean toolchain it is built with
    (`docs/rules/ci-and-workflow.md` § Releases), of the pre-release
    edition `0`, whose elaboration is fixed by the pinned release
    ({ref "files-editions"}[Files, editions and the host boundary]). The
    forms of programs, modules and their imports, datatypes, definitions,
    case analysis and patterns, the representation and the decoding,
    notes and entries, are illustrated in {ref "program-language"}[Writing a Geb program],
    whose manifest, sources and examples are checked by the manual's build.
    {ref "first-authoring"}[Writing a first Geb development] covers proof documents.
    For release acceptance, a fresh clone of a client made from the template fetches the
    published release, installs its Geb and patched Paredit extensions in VS Code Insiders,
    follows an import into the library and checks and runs the same program as its CI
    workflow. Both paths use the packaged executables without Lake.
    The release workflow runs this check with `scripts/tests/client-acceptance.sh` at the tag.
11. Complete. Report in the editor as a source is edited. Under
    `geb.checkOnSave` the extension checks each saved source. The
    obligations view reads open buffers and shows a datatype hole at its
    source occurrence with its expected type and local variables. A
    well-typed filling clears the obligation and a delayed reply to an
    earlier edit is discarded. A false example in an imported library
    selects its example form in Problems. Find All References and Rename
    Symbol use the declaration resolver across open buffers, and the
    grammar scopes the names of forms at list heads
    (`editors/vscode/test/`, {ref "editing"}[Editing]).
12. Complete. The reader's tokenizer and parser fold over bytes and tokens in constant call depth.
    The proof documents use the same fold steps as the kernel checker, term traversal and
    expression expansion, `Check.typeInStep`, `Subst.travStep` and `Datatype.expandExprStep`.
    The bootstrap sources use generic definitions of lists, optional values and computations.
    In particular, `Combinator.Comp.bind` composes computations at any two value types.
    These programs determine the compiler image, the mirrors and the statements checked by
    the soundness developments. Regenerate a combined change once with
    `scripts/bootstrap.sh regen`, `scripts/authoring.sh regen` and
    `scripts/certificates.sh regen`. Their checks and `scripts/proofs.sh` verify the results
    ({ref "improvements"}[Improvements]).
13. Complete. Compile, run and interact reuse the workspace's kept
    manifest layers. Compile, prove and replay evaluate each example
    from the same checked program state. When a client or example first
    uses an earlier datatype's recognizer, the reader inserts it at its
    declaration in the saved kernel forms. The comparison with uncached
    commands checks image bytes, runtime outputs and example verdicts, including
    a change to a library that falsifies a client example
    (`scripts/tests/test-client.sh`,
    {ref "improvements"}[Improvements]).

### The order of the remaining work
%%%
tag := "downstream-order"
%%%

Steps 1 through 13 are complete.

Each stage-test comparison shares a loaded compiler across its inputs.
The stage-0 example comparison took 3.0 seconds with repeated loading
and 0.5 seconds with one load ({ref "improvements"}[Improvements]).
Exercise host-tool changes in the client with the editor's reports. When an edit to the
imported `Lists.reverse` fails typing, the client editor test checks that Problems selects
the offending operand and reports its expected and actual types.

The proof work in {ref "the-next-phase"}[The next phase] proceeds alongside
the client. Proof documents state theorems over the datatype language
({ref "typed-statements"}[Statements over the datatype language]), and the
library states its first over its datatypes. A theorem about the members
of a datatype is proved by cases on a member's constructor, a tactic of
the prover written in Geb and a script of version 8 of the proof profile
({ref "member-cases"}[The case analysis of a member of a datatype]), by
which the library proves that an optional value, a failure of a request
and a request are each rebuilt from their case analyses. In proof profile
12, `member-cases` also reverts selected hypotheses about the member and
introduces them at each constructor. The `some` case of `option-of-or-else`
in `library/Optional.proofs.geb` uses the resulting equation about its
field. The first deduction of the
datatype language's soundness, at an atom, is ported from its Lean driver,
and its certificate replays from Geb source
({ref "datatype-atom"}[The soundness of the datatype language at an atom]).
Its successor, `datatype-list.proofs.geb`, proves the eight keyword
cases of `DatatypeList.lean`, `datatype-apply.proofs.geb` the
soundness at an application of `DatatypeApply.lean`, with the equations
of the stages at an application as hypotheses, and
`datatype-stages.proofs.geb` those equations and the soundness without
them, `datatype-lam.proofs.geb` the soundness at an abstraction of
`DatatypeApp.lean` and `DatatypeLam.lean`,
`datatype-assembly.proofs.geb` the soundness at a list headed by an atom
that no keyword names or by a list, of `DatatypeAssembly.lean`, and
`datatype-data.proofs.geb` the soundness at the representation of a
datatype's member, of `DatatypeData.lean`. Its successor,
`datatype-datum.proofs.geb`, proves the soundness at a datum, of
`DatatypeDatum.lean`. Like the representation
document, `datatype-folds.proofs.geb` imports the assembly document. It
proves the cases of `DatatypeFolds.lean` for `fold`, `para`, `iter`,
`foldr` and `lcase`. `datatype-lists.proofs.geb` imports the
representation and folds documents and proves the soundness at every
list, of `DatatypeLists.lean`. Its successor, `datatype-sound.proofs.geb`,
proves soundness at every tree by rose-tree induction, given soundness at lists
headed by `datum`, `decode`, `case` and `cata`. The decoding lemmas in `datatype-decode.proofs.geb`
import the representation document for its theorem that no reader keyword names
a typed source form's erased expansion. The decoding and datum documents together
supply the premises of the soundness proof in `decode-case.proofs.geb`.
`datatype-case.proofs.geb` imports that document and the folds document
and proves the soundness of the walk of a clause's fields in a case
analysis, of `DatatypeCase.lean`. The `datatype-den.proofs.geb` document
imports the case document and proves what the forms written by the
recognizer generator denote (`denDev` in `DatatypeRecognizer.lean`).
`datatype-walk.proofs.geb` continues it with the walk of a constructor's
fields and the test of the rest of its children (`walkDev`).
`datatype-recognizer.proofs.geb` continues it with the test of a datatype's
constructors and the bits of a tree's memberships (`recognizerDev`).
`datatype-recognizer-fold.proofs.geb` continues it with the recognizer of a
datatype (`recognizerFoldDev`).
`datatype-constructor.proofs.geb` continues it with the fields of a
datatype's constructors (`constructorDev`).
`datatype-constructor-body.proofs.geb` continues it with the constructors'
bodies (`constructorBodyDev`).
`datatype-constructor-lam.proofs.geb` continues it with the abstractions over
their fields (`constructorLamDev`).
`datatype-constructor-nest.proofs.geb` continues it with the constructors'
definitions (`constructorNestDev`).
The checker's runs over program forms (`programDev` in `DatatypeProgram.lean`)
are in `datatype-program.proofs.geb`, which imports the tree lemmas.
`datatype-program-read.proofs.geb` continues it with the reader and typing steps
at definitions and at type and numeral abbreviations (`programReadDev` and
`programCheckDev` in `DatatypeProgramRuns.lean`).
`datatype-program-expand.proofs.geb` continues it with the expansion's steps
(`programExpandDev`).
`datatype-program-prefix.proofs.geb` continues it with the beginnings of the runs
(`programPrefixDev`).
`datatype-program-out-step.proofs.geb` continues it with the expansion's step
from a state with forms written (`xpStepOut`).
`datatype-program-out.proofs.geb` continues it with the expansion's run from a
state with forms written (`xpRunOut`, `typedFormsCons`).
`datatype-program-lists.proofs.geb` imports the atom document and proves the
indices of names in lists extended by further names (`programListsDev`).
`datatype-program-lookup.proofs.geb` imports it and the read document and proves
the typing's lookups and the reader's terms (`programLookupDev`).
`datatype-program-inv.proofs.geb` continues it with the invariants a
definition's reading preserves (`programInvDev`).
`datatype-program-kernel.proofs.geb` imports the normalization base and proves
the kernel check's runs over a program's terms (`programKernelDev`).
`datatype-program-plain.proofs.geb` imports the normalization base and proves
the test of the definitions' bodies (`programPlainDev`).
`datatype-clauses.proofs.geb` imports the case document and proves the
soundness of the chain of a case analysis's clauses, of
`DatatypeClauses.lean`.
`datatype-case-sound.proofs.geb` imports the clauses document and proves
the soundness at every list the keyword of case analyses heads, of
`DatatypeCaseSound.lean`.
`datatype-cata.proofs.geb` imports the case-sound document and proves
the soundness of the walk of a structural recursion's clause's fields,
of `DatatypeCata.lean`.
`datatype-cata-clauses.proofs.geb` imports it and proves the soundness of
a structural recursion's clause, of `DatatypeCataClauses.lean`.
`datatype-cata-chain.proofs.geb` imports the clauses document and proves
the soundness of the chain of a structural recursion's clauses, of
`DatatypeCataChain.lean`.
`datatype-cata-sound.proofs.geb` imports the chain document and proves
that the kernel's fold of trees converges at every tree, of
`DatatypeCataSound.lean`.
`datatype-cata-core.proofs.geb` imports it and proves the soundness at
the typing's node of a structural recursion, of `DatatypeCataCore.lean`.
`datatype-cata-src.proofs.geb` imports the core document and proves the
soundness at every list the keyword of structural recursions heads, of
`DatatypeCataSrc.lean`.
`datatype-closed.proofs.geb` imports the soundness document and the
structural recursions' sources document and proves the soundness at every
tree without hypotheses, of `DatatypeClosed.lean`.
`datatype-program-empty.proofs.geb` imports the closed document, the
constructors' nesting document and the program documents `out`, `inv`,
`kernel` and `plain`, and begins the chain of the `datatype-program-*`
documents, each importing its predecessor, that proves the developments of
`programSoundGroups` in `DatatypeProgramSound.lean`, ending in the soundness
of a whole program (`datatype-program-sound.proofs.geb`) and its statement as
one formula without hypotheses (`datatype-program-closed.proofs.geb`).
Each further port goes in a document that imports
the developments it uses. The section on the atom gives what the first port
found of the proof runner's costs, a companion's default normal form and
the preparation of a script's rules among them. For the bulk port,
{ref "searches-remaining"}[The searches' remaining time] gives the cost
of rule selection, matching and traversal in `datatype-app` and the time
saved by replaying its declarations in the certificate tests alone.
The proof-hole checker is now in Geb. The editor's obligations view
displays the holes of the datatype language (step 11). The compiler image's
`mainReport` returns the checked bundle or a structured rejection
({ref "improvements"}[Improvements]). Integrate changes to each committed
artifact one at a time. The proof-hole checker is the final
layer of the metalogic mirror.
Changes to the proof runner for datatype
statements or tactics needed by a proof script regenerate its emitted Lean
(`scripts/authoring.sh regen`).

Two tests in the Geb repository exercise the client template.
`scripts/tests/client-acceptance.sh` opens a fresh clone made from the template with its
pinned Geb checkout in VS Code Insiders, follows an import into the pinned
library, edits and checks a generic definition, builds the manifest that CI
builds, and runs the client to write, migrate and apply a typed value.
`scripts/tests/test-client-upgrade.sh` upgrades the pin of the client's
previous revision, migrates the saved input, transports and replays the
client's theorem, and checks the output of the upgraded client on that input
(step 6). Other editors can reuse the navigation index and proof cache
through a general protocol. Network storage follows its own acceptance
condition. The second host and the comparison of machines follow the
bootstrap.

## The bootstrap

Computation:

* Complete. The seed ({ref "kernel-in-lean"}[The kernel runs in Lean]):
  the kernel's syntax, its type checker
  and evaluator, the primitives and the reader, with numeral
  abbreviations for labels, the reader's printer and the retraction law
  between them.
* Complete. {ref "definitions-and-images"}[Definitions and images]:
  closed bundles, the image
  format and the host driver `geb-kernel`. The names of bound variables
  and comments beside a bundle are retained for kernel declarations;
  their correspondence through module and datatype elaboration remains.
* Complete. {ref "geb-grows-in-itself"}[Geb grows in itself]: the
  stage-0 compiler in the kernel's syntax, the datatype language's
  expansion, the stage-1 compiler written in the datatype language, and
  their fixed points.
* Complete. The Lean backend ({ref "speed-and-second-host"}[Speed and a
  second host]):
  `bootstrap/stage1/lean.geb`, the committed `bootstrap/compiler.img`
  and `bootstrap/lean/GebBoot.lean`, and the executable `geb-compile`.
* Complete. The datatype language's completion
  ({ref "datatype-completion"}[The datatype language's completion]),
  before substantial authoring:
  datatype names as types distinct from the type of trees, checked at
  every use, a datatype reaching the trees only through its
  representation and its decoding by its generated recognizer, both
  written explicitly; type parameters checked opaquely; and the soundness
  of the typing, proved with the prover in Geb and transferred to Lean
  under conditions on what the expansion writes and on the names a form
  declares, whose proofs follow the bootstrap.
* Complete. {ref "choice-of-machine"}[The choice of machine]: the
  interface of a machine, the inhabitation of a type of the metalogic by
  a term that the checker checks. Lean's is the machine of the
  bootstrap. The machines specialized behind the interface, their
  comparison, the second host and the compilation targets other than
  Lean follow the bootstrap
  ({ref "after-the-bootstrap"}[After the bootstrap]), where the parts of
  them that are constructed are listed.
* Complete. Accelerations ({ref "speed-and-second-host"}[Speed and a
  second host]): native code bound to a definition by its name in the
  Lean the compiler emits, proved in Lean equal to the definition, and
  run beside it in a shadow mode that compares the two. The conversion
  checker's reduction by the environment machine and the hash written in
  Geb are accelerated.
* Complete. The Geb serializer's list processing in constant depth:
  data accumulators for digits, preorder traversal and byte packing;
  the fold counting the nodes still follows the tree's depth.
* Complete. The Geb reader scans bytes and parses tokens in constant call depth. The stage
  tests load each compiler once per comparison ({ref "improvements"}[Improvements]).
* Complete. The compiler's time, the section on improvements: its
  division among the compiler's stages, each stage's time linear in the
  program, and the compilation of a program a layer at a time from the
  kept states of the layers before
  ({ref "downstream-authoring"}[A Geb library and its downstream
  application]).

Logic ({ref "logic"}[The logic]), Gödel's T and then the metalogic, as
the sections below detail:

* Gödel's T over rose trees, the equational theory of the kernel's
  terms:
  * Complete. The rules and their soundness in Lean, and the checker
    written in Geb, with its prover begun; both are retired, equations
    between kernel programs being proved in the metalogic, and their
    proofs remain and are checked.
  * Complete. The proofs about the compiler's components: those of the
    prelude's lists and labels and of the checker's accessors, in Gödel's
    T; the type checker's preservation of types by weakening and by
    substitution and the datatype language's expansion's identity on
    programs of kernel forms, in the metalogic, about the components'
    translations; and the reader's inverse to the printer, the Lean
    retraction carried to the reader and the printer written in Geb by
    their agreement with Lean's.
* The metalogic, the free topos in one presentation:
  * Complete. The rule set with its checker in Lean, sound, and the
    proof that every model is an elementary topos with the data
    objects, with its converse ({ref "rule-set-models"}[The rule set and
    its models]).
  * Complete. The model in Lean with functional relations
    ({ref "functional-relations"}[Functional relations and the checker of
    Gödel's T]), with a model of the theory from a topos with chosen
    structure and the data objects, Lean's
    functions as graphs in it, and the bridge from mathlib's elementary
    toposes.
  * Complete. The definitional extension with its unfolding theorem,
    for the models ({ref "definitional-extensions"}[Definitional
    extensions and shared certificates]). The unfolding of certificates
    is ready.
  * Complete. A prover prototyped in Lean, and with it the measurement
    that decides when the Mitchell–Bénabou language is written, both
    criteria failing ({ref "when-mb-written"}[When the Mitchell–Bénabou
    language is written]).
  * Complete. Certificates over a store of shared terms, checked with
    the typing of their terms inferred.
  * Complete. The Mitchell–Bénabou language's terms, compilation and
    definitions, with the proof that compiling agrees with unfolding in
    every model, the laws of its renaming and substitution, and the
    benchmark's theorems stated in it.
  * Complete. Its derivations of equations, its logical rules, and its
    connectives, comprehension and description, each with its checker
    proved sound.
  * Complete. Its types built in, the mixing of the two presentations
    and its completeness ({ref "mb-types-mixing-completeness"}[Types
    built in, mixing and completeness]), in order:
    * Complete. The arrow a functional relation determines, a definition
      of the combinators; binary coproducts and the initial object; and
      rose trees over a type of labels, with induction on rose trees.
    * Complete. Citations between the two checkers: a derivation of the
      language citing a certificate of the combinators, and a
      certificate citing a theorem of the language, in a development
      of declarations of both kinds.
    * Complete. Definitions of the language and primitive arrows
      declared in a development, each confirmed by its compilation, by
      the checker's inference, or by a certificate that may cite the
      theorems before it.
    * Complete. Object definitions declared in a development: objects
      of the combinators in object parameters, which name types of the
      language.
    * Complete. Quotient types: the coequalizer of a relation's
      projections, with its rules.
    * Complete. The partial Horn logic's term model and completeness
      theorem, the completeness of the language citing certificates,
      and the round trips of the compilation.
  * Complete. The choice whether Gödel's T keeps its own checker: its
    measurement, the translation's soundness, and the decision, to
    retire the checker of Gödel's T.
  * Complete. The checker written in Geb, the language's completeness
    having settled its rules, compared with the Lean checker at the
    developments of the language's tests and at variants of each
    ({ref "logic"}[The logic]).
  * Complete. The translation of kernel programs written in Geb and
    proved in Lean to agree with the Lean translation: its translations
    of a program, of a translated program's constants and of a theorem
    of Gödel's T, at every input, are the Lean translation's.
  * Complete. The checker's prover, its tactics and the combinator
    prover written in Geb, each proved in Lean to agree with its Lean
    prototype, so that the provers written in Geb construct exactly the
    derivations and certificates the Lean provers construct.
  * Complete. The proof in Lean that the checker written in Geb agrees
    with the Lean checker: its denotation, at every development, is the
    Lean checker's result, by the method of the checker of Gödel's T
    ({ref "logic"}[The logic]).
  * Complete. The base checker's evaluation in the checker written in
    Geb ({ref "base-checker-evaluation"}[The base checker's
    evaluation]): the inference of a type alone, with the parts of a
    type read from its former's label and its test by a fold, and the
    weakening of a hypothesis where a rewriting reads it, as the Lean
    checker's compiled code has them, and the prover's reduction as
    compiled, in the prover written in Geb, each transcribed with its
    agreement. No stored certificate is checked or searched by them
    during the bootstrap, so none of it bears on the searches' time.
    `check` in `derivation.geb` is written in a form the
    elementary-affine search accepts; the reduction in `prove.geb` is
    rewritten so with the rest of the metalogic's sources
    ({ref "interaction-net-affine-certificates"}[Elementary-affine
    certificates]).
  * Complete. Stronger checkers admitted beside it by relative
    soundness, each by a translation of its certificates into the
    metalogic's derivations, proved in Lean during the bootstrap
    ({ref "metalogic-and-checker"}[The metalogic and its checker]). Two
    are required by the bootstrap, and both are complete: the checker
    with a step of conversion to a normal form under named rules, the
    evaluation of primitives at literals among its rules, the provers'
    bound fixed above every stored derivation by a recorded measurement
    ({ref "measurements"}[The measurements]), and the checker of holes in
    proofs, admitted beside it
    ({ref "the-next-phase"}[The next phase]). The first is written in
    Lean beside the Lean checker (`Geb.FreeTopos.Internal.convCheck`),
    its rules decided by the measurement of the next phase: each step of
    conversion names one of the prover's reductions with its rules and
    computes the reduction's result alone, the derivation the reduction
    computes being, by a theorem in Lean, one the base checker accepts
    with that result, so that it is sound relative to the base checker,
    and an application of a theorem finds its instance by matching; it is
    transcribed into Geb (`bootstrap/free-topos/conversion.geb`), with
    its environment machine and its check of a development's
    declarations, and the transcription proved in Lean to agree with it,
    the reduction by the machine among its steps; the Lean the compiler
    emits then takes the machine in Lean as an acceleration, by that
    agreement; the provers and the
    tactics, in Lean and in Geb together, name a reduction by its step
    in place of the derivation the reduction computes where that
    derivation has more nodes than a bound, their agreement proved at
    those certificates; and the stored developments' certificates are
    its certificates, measured with their reductions named by steps and
    kept at derivations, whose checks take less. The step of the
    environment machine rewrites by hypotheses and by the development's
    theorems, as the prover's normalization does. The proof script `machine`
    joins the sides of an equation by two such steps. The reduction tactics
    name the steps `norm` and `eval`. The proof script `literals` evaluates closed arithmetic
    subterms after exposing them by reduction, including beneath a translated leaf.
    The checker evaluates primitives at literals in Lean and Geb
    (`Geb/Prototypes/FreeTopos/Literals.lean` and `bootstrap/free-topos/literals.geb`).
    A step rewrites the
    library's addition, truncated difference, multiplication, equality,
    less, quotient and remainder, and logarithm, the definitions they
    apply, and the components of a pair, at numerals, to the literal of
    the value the arithmetic of the natural numbers computes, admitted by
    the definitions' equations at the numerals' bits, theorems of the
    development, through a proof in Lean that rewriting by them reaches
    that literal ({ref "conversion-continuation"}[Completing the checker
    with a step of conversion]). The checker of proof holes is written
    in Lean and Geb over those conversion rules. The Lean checker has a
    conditional soundness theorem
    ({name}`Geb.FreeTopos.Internal.ProofHoles.holeChecks_sound`), the
    checker written in Geb is proved in Lean to agree with it at every
    sketch none of whose steps names a prepared theorem (`checks_eq` of
    `GebTests/Prototypes/FreeTopos/Agreement/ProofHoles.lean`), and both
    return completed proofs as conversion certificates
    ({ref "typed-holes"}[Typed holes]). Open sketches translate to
    conditional conversion certificates through closed lemmas, including
    rose-tree uniqueness premises and embedded sequent certificates.
    The checker of the shared
    certificates, by unsharing, is required if measurement shows the
    checking or storage of certificates to need it, and follows the
    bootstrap otherwise.
  * Complete. The language as a signature of the Logical Framework,
    whose goals Canonical searches and whose proofs decode to the
    language's derivations, for experiment
    ({ref "search-synthesis"}[Search and synthesis]): the fragment of the
    natural numbers, lists, rose trees, binary coproducts and the initial
    object, whose folds and case analysis are the language's with
    parameters, in any number of object variables, and the signature of
    a development, with its theorems, definitions and their unfoldings,
    object definitions, primitive arrows, quotients and descents, the
    terms Canonical finds decoded and checked as derivations of the
    language. The Geb-native refinement search that it informs follows
    the bootstrap.

Extension:

* Complete. Closed bundles referring to definitions by position
  ({ref "definitions-and-images"}[Definitions and images]).
* Complete. {ref "content-identity"}[Content identity]: identifiers as
  CIDs whose multihashes are of BLAKE3, and their codec; its input,
  recorded in
  `docs/definitions.md` § Content identity; the hash written in Geb and
  compared with a host binding; the migration from positions to
  digests, the linker, the tree of modules and the re-keying of
  annotations. The freezing of the payload and of the format of
  identifiers is deferred until durable identifiers are published.
* Complete. The syntaxes of {citet RFC9804}[] and the Geb authoring
  profile, reading into one document type with proved retractions, and
  the importer from the present syntax
  ({ref "rfc9804-syntaxes"}[The syntaxes of RFC 9804]); a printer for the
  kernel's terms with the retraction law
  ({ref "kernel-in-lean"}[The kernel runs in Lean]).
* Complete, its acceptance met, the parts it leaves stated with their
  states in the plan's table of the states of its sections.
  {ref "authoring-compatibility"}[Authoring across bootstrap
  revisions]: preservation of source documents, bindings and dependency
  references through format changes. Checked filling of one contextual
  term hole in Lean, source documents keeping comments as decorations with
  their retraction and formatter, adopted over `bootstrap/`, and the
  authoring profile read by the seed and by the Geb reader, rejecting
  duplicate and reserved names, with quoted atoms in the sources, are
  complete, as are the canonical, basic transport and advanced encodings
  of the strict encodings of RFC 9804 with their retraction. Modules with
  parameters, imports, export lists and named telescopes are complete,
  and {ref "proposition-parameters"}[propositions as module parameters]
  are complete, each import recorded as an instance with its
  certificates, whose obligations a proof document checks with the
  theorems about the module, proved at each instance, the library's
  monoids their first consumer; a theorem proved once over a module's
  parameters follows the bootstrap. The executable
  `geb-compile` reports what rejects a program at the line and column of
  the declaration, atom or parenthesis concerned, manifests with editions
  record each program's sources and entry points, and a durable document
  records the versioned profile of its syntax, the schema of its notes and
  its prose, its notes holding examples and links. Comments are read as
  the recorded subset of Verso's markup, and every reference in them and
  in the notes' links resolves, as `geb-doc` checks. Module elaboration
  expands `let*` and `cond` and renames binders before datatype expansion.
  Emitted Lean qualifies references and escapes names injectively. Patterns
  repeat `&` and use `_` for an ignored field. The editor supports structural
  editing, formatting and navigation on unsaved buffers, scoped completion
  and kernel obligations ({ref "editing"}[Editing]). Proof documents state
  theorems over kernel types and the internal language, import earlier
  theorems, report goals at holes and failed steps, and replay saved
  certificates. Version 6 expresses the proof of the evaluator's fundamental
  lemma, version 7 states theorems over the datatype language, whose
  terms the compiler types and erases, and version 8 proves a theorem
  about the members of a datatype by cases on a member's constructor. The
  authoring tools cache proved theorems and retain a development's
  documents, elaborated definitions and certificate. The first literate
  inclusion renders its documentation. The next work follows
  {ref "downstream-authoring"}[A Geb library and its downstream application].
  Bounded search fills datatype holes with local variables and nested applications of constructors
  and functions, checking the module's examples
  ({ref "search-synthesis"}[Search and synthesis]). The search supplies explicit type arguments
  to generic functions. Given a proof document, it reports a filling only where the prover
  written in Geb proves the document's theorems about the filled program. The
  proofs the verification boundary requires are complete
  ({ref "verification-boundary"}[The verification boundary]). Geb-native
  refinement search follows the bootstrap.
* Complete. {ref "polymorphic-definitions"}[Polymorphic definitions]:
  definitions, functions and datatypes' declarations with type
  parameters of their own, checked at opaque arguments where they are
  declared and instantiated by module elaboration where they are used.

## After the bootstrap
%%%
tag := "after-the-bootstrap"
%%%

Every item follows the bootstrap: those of two lists, and the
remainders of the further requirements
({ref "further-requirements"}[Further requirements]), each stated in its
row: certificates in envelopes in place of the tables of
`bootstrap/certificates/`, the migration of stored and quoted values of
datatypes of code, atomic updates of several artifacts and persisted
drafts, reports of the exhaustion of the search steps' case-split
budgets, and richer navigation and expression-level prose in the
literate pages. Those of the first list wait
on it: each is written in Geb, and each proof in the metalogic, a proof
about programs being about their translations:

* The Geb-native refinement search, first
  ({ref "search-synthesis"}[Search and synthesis]): refinement over
  Geb's terms and derivations, with contextual metavariables and
  suspended constraints, its checker the checker of holes in its
  suspending form, which the bootstrap writes, and its grammar of heads
  and rules informed by the measurements of the language as a signature
  of the Logical Framework. It is the lasting implementation of the
  search that Canonical serves in experiment during the bootstrap, and
  Canonical is removed when everything done or planned with it is
  writable by it (`TODO.md` § Triggers).

* Among the first items, the datatype language's soundness of every
  source the compiler accepts
  ({ref "datatype-completion"}[The datatype language's completion]).
  The soundness's transfer to Lean holds of a program under conditions
  on what the expansion writes for it, besides the passes' successes:
  that each body written for a definition passes the test of source
  forms, that each marker is the one its datatype's atom finds among
  the markers, that each marker's datatype is named by an atom other
  than the trees' type's and the unit type's, that each marker has at
  most one constructor of each label, and that no name a form declares
  is one of the implementation's. Their proofs of every program on
  which the passes succeed, the last of the forms module elaboration
  gives the expansion, remove them from the statement.
* The proofs of the steps that
  {ref "verification-boundary"}[The verification boundary] gives as
  tested and the bootstrap leaves so, by which correctness is carried
  through the whole path that runs a program: the tokenizer of
  `bootstrap/reader.geb` and the erasure of notes; the reading and the
  typing of each form against the declarations it mentions, which the
  compiler runs, against the reader's bundle and the typing the
  soundness is proved of, and the agreement of the two compilers; the
  loading of the Lean the compiler emits for the compilers, the
  kernel's checker and evaluator and the proof runner; the proof
  runner's reading of statements and scripts, that the formula a replay
  checks is the statement as written; and the hash and the linker
  written in Geb against Lean's.
* The setoid language: quotients whose respect is proved, subset types by
  propositions, definitions by equations whose unique solution is
  proved, and dependent products of families, each a construction of
  the metalogic's topos.
* Internal universes and internal category theory: the universe of
  datatypes, whose codes are their recognizers as elements of `2^T`, and
  the universe of subobjects of the trees, with codes in the power object
  `Ω^T`, each interpreting a code by membership; internal categories
  carried by subobjects of the trees, a category and one of its objects
  forming a parameter of an ordinary type; and the conversion of code
  generic over opaque type parameters into code over a universe, by the
  logical functor the generic family determines. No universe interprets
  every object of the free topos, truth being undefinable
  ({citet Tarski1935}[]). {ref "datatype-completion"}[The datatype
  language's completion] details both.
* The richer forms of definition of `docs/definitions.md`: well-founded
  and guarded blocks, presentations, presheaf signatures, and a binding
  language with its substitution laws; modules precede them, before
  substantial authoring
  ({ref "modules"}[Modules]). Their Lean
  prototypes under `Geb/Prototypes/Definition/` are constructed.
* The mathematics the repository formalizes in Lean: polynomial
  functors and their W-types and M-types, the presheaf parametric right
  adjoints and their inductive-recursive codes, the quotient polynomial
  functors of the chapter on them, the decision problems, and the
  constructive fragment of the Lean and Idris developments that the
  libraries consume.
* The optimized representation of the chapter on value representation,
  after its decision gates, and the further concrete syntaxes of
  `docs/concrete-syntaxes.md` § Roadmap.
* Theorems about the metalogic proved in it: the equivalence of the
  free topos with the rose-tree object and the free topos with a natural
  numbers object; and the extraction of programs from proofs of
  totality, through a realizability topos.
* A theorem about Gödel's T, conjectured: its category of contexts
  under equational hypotheses is a cartesian closed locos. A locos
  is a finitely complete category with stable disjoint finite coproducts
  and parameterized list objects ({citet Cockett1990}[]), in the terms
  of {citet Maietti2010}[], Definition 2.5, a lextensive category with
  parameterized list objects; Maietti states Cockett's formulation of
  the list objects, by recursive objects that the pullback functors to
  the slices preserve, equivalent to hers. In a cartesian closed
  category a list object is parameterized, by currying, as a natural
  numbers object is ({citet Maietti2010}[], Section 2), and as
  {name}`Geb.FreeTopos.listRec_param_exists` constructs the parameterized
  fold in a model of the metalogic's theory. The kernel's
  types include no coproducts, and the conjecture rests on their
  construction from the others (the section on Gödel's T).
* The Mitchell–Bénabou language's terms inside the combinators' terms,
  the direction of the two presentations' mixing that the bootstrap
  leaves; and the language's own term model, of its provably functional
  relations after {citet LambekScott1980}[], proving its rules complete
  without citations of certificates, with the isomorphism of its
  quotient types and the objects of equivalence classes that power
  objects construct.
* A backend without Lean, a milestone separate from the bootstrap (the
  section on what self-compilation establishes).

Those of the second list are the hosts and machines other than Lean's,
with the typing that serves them. The bootstrap's end point excludes
them, by the decision on its scope, and they are deferred until it is
reached. Parts of them are constructed, as prototypes, and are not
continued before the bootstrap ends. Among the items, the comparison of
machines precedes the second host and the interaction-net target:

* The interaction-net arm of
  {ref "choice-of-machine"}[the choice of machine]. Complete: its first
  stage, a kernel program's interaction system, duplicating no λ-value,
  with a sequential reducer in Lean, by which every accepted closed
  program from trees to trees reaches a normal configuration whose
  read-back is its denotation; and the finite-net representation,
  confluence across schedules and graph-runtime refinement, which are
  boundary-preserving renaming, commuting reductions, and executable
  graph reduction proved to compute the denotation of every accepted
  closed tree-to-tree program. Deferred: the first-stage benchmark
  harness, the benchmark programs run through the first stage's graph
  runtime, each result compared with the denotation; the second stage,
  closed-function nets
  ({ref "interaction-net-stage-two"}[Stage 2: closed-function nets]);
  the stages after it; and the structural elimination and reflection
  for nets of `docs/reflective-polynomial-evolution.md`.
* The elementary-affine decorations of the bootstrap's programs
  ({ref "interaction-net-affine-certificates"}[Elementary-affine
  certificates]): each program typable with first-order data copied
  natively, its decoration found by an untrusted search and checked in
  the build by a checker specified in Lean and written in Geb; and
  later, elementary affine logic without the exemption. Complete: the
  search with z3, `scripts/eal/eal.py`, with a decoration per use of a
  definition and the certificates it writes; the checker specified in
  Lean, {name}`Geb.Affine.check`; the checker written in Geb,
  `bootstrap/affine.geb`, proved in Lean to agree with it; the search
  written in Geb, `bootstrap/affine-search.geb`, whose verdicts agree
  with those of the search with z3; and the rewriting of the definitions
  the searches rejected in the sources proper to the metalogic, but for
  the conversion checker's step at the application of a theorem.
  Deferred: that step; the rewriting of the definitions the searches
  reject in the compilers' sources, among them `resolve`, `typeIn` and
  `expandExpr`, which the metalogic's program includes, so that no
  program is typable as a whole before it; and, waiting on that
  rewriting, the check in the build.
* The comparison of machines
  ({ref "choice-of-machine"}[The choice of machine]): the environment
  machine, the compilation to the triage calculus, native code with
  forks over a node's children, the measurements across these arms and
  the staged interaction system, and the selection among them of the
  machines that stand behind the interface for kernel programs.
* The second host
  ({ref "speed-and-second-host"}[Speed and a second host]), waiting on
  the comparison of machines: the evaluator and loader in Rust,
  reproducing the stage-0 and stage-1 fixed points, which is diverse
  double-compiling across hosts; and with it, general typed entry
  points and step-bounded execution with resumption.
* The interaction-net target
  ({ref "speed-and-second-host"}[Speed and a second host]), waiting on
  the comparison of machines: a compiler written in Geb to the staged
  interaction system, run on a runtime pinned to a revision and tested,
  within the limits on duplicating λ-values of the section on
  operational semantics; HVM4 serves as an external back end for
  measurement and for searching certificates.

# Decisions

The following are fixed; the plan builds on them.

* Scope. The bootstrap has one host, Lean, and ends at a complete
  development process for Geb implemented in Lean and for Geb
  implemented in Geb ({ref "downstream-authoring"}[A Geb library and its
  downstream application]). A second host, every machine other than
  Lean's with its compilation target, the continuation of the
  interaction-net development and what remains of the elementary-affine
  typing follow it ({ref "after-the-bootstrap"}[After the bootstrap]).
* Proofs. During the bootstrap, correctness proofs are Lean proofs:
  the kernel's evaluator is proved to agree with the kernel's
  denotation, and every codec with its decoder. The proof checker for
  the metalogic is a Geb program written after Geb compiles itself,
  and its soundness proof stays in Lean: the Lean checker is proved
  sound, and the denotation of the checker written in Geb is proved in
  Lean to agree with it, a proof without which the bootstrap is not
  complete.
* Kernel. The kernel language is Gödel's System T
  {citep Goedel1958}[] over rose trees: simple types built from the
  single base type of rose trees by products, function types and lists,
  the constructors and destructors of rose trees, and folds whose
  result may be of any type, one whose step sees the leaf of a node's
  label and one whose step sees the node itself. Every program terminates,
  and its denotation is
  a Lean function. The functions it defines are those of System T over
  the natural numbers, the recursive functions provably total in Peano
  arithmetic (Section 7.4.2 of {citet GirardLafontTaylor1989}[]),
  since a rose tree is coded by a natural number. The resource target
  of the bitstring-metalogic design, polynomial time and linear space,
  and the logarithmic-space recognizers of the value-representation
  chapter are theorems about particular programs, witnessed by the
  function algebras the repository formalizes, not restrictions of
  the kernel.
* Stage 0. The first Geb code is written directly in the kernel,
  spelled as readable S-expressions. There is no compiler written in a
  host language: Geb grows by elaborators written in Geb.
* Semantics. The reference semantics of the kernel is its denotation.
* Machine. The interface of a machine is the inhabitation of a type of
  the metalogic: given a type, a machine returns a term of it, which the
  checker checks. No particular machine is chosen in its place, an
  environment machine, the tree calculus and interaction nets each being
  specific where the interface is general. Such machines stand behind
  the interface for the types they are specialized to, Lean's during
  the bootstrap, and are compared after it, by measurement on the same
  kernel programs ({ref "choice-of-machine"}[The choice of machine]).
* Layers. Above the kernel, the language grows in three layers. The
  datatype language is computational: named datatypes whose
  constructors and structural
  recursion are derived from their declarations, case analysis,
  functions with result types, type parameters instantiated at
  elaboration, and quotients only by computable normal forms. A datatype
  is the initial algebra of its declaration, a type distinct from the
  type of trees, reaching them only through its representation, the
  unique algebra morphism into them, and its decoding by its recognizer;
  generic code over an interface, a theory, is a module parameterized by
  it, and a model of it instantiates the code; a definition generic in
  types alone takes type parameters of its own (the decision on
  polymorphic definitions). Its types
  denote objects of the category of recognized types over the functions
  the kernel defines, which has finite limits and finite coproducts;
  that category has no subobject classifier for propositions about
  programs (the necessity theorem of `Geb/Prototypes/Typechecker/`'s
  classifier module), so logic is not a construct of the datatype
  language. The metalogic ({ref "logic"}[The logic]) holds propositions
  and their proofs about kernel programs, equations between them among
  the propositions, stated of the programs' translations into its
  internal language. The setoid language, built on it, adds subset
  types by arbitrary
  propositions, quotients whose respect for their relation is proved,
  and definitions by equations whose unique solution is proved; it is
  the setoid completion of the datatype language with its obligations
  discharged in
  the metalogic. Type parameters are instantiated at elaboration
  because the polymorphic λ-calculus has no set-theoretic model, which
  the kernel's denotation in Lean types requires.
* Datatypes. The datatype language's completion precedes substantial
  authoring, entire: datatype names as exact types checked at every use,
  the representation and the decoding written explicitly where they are
  used, generated recognizers, type parameters checked opaquely, and the
  soundness of the typing, proved with the prover in Geb
  ({ref "datatype-completion"}[The datatype language's completion]).
  Type parameters are sorts through the bootstrap. After it, among the
  first work written in Geb, category theory is internalized and type
  parameters become parameters over internal universes defined from the
  topos's structure, the datatypes' codes in `2^T` and the subobjects' in
  `Ω^T`, each interpreted by membership; no universe interprets every
  object.
* Polymorphic definitions. A definition takes type parameters of its
  own, supplied where it is used, as the kernel's constants and its type
  of lists take theirs, and a datatype's declaration likewise. They
  precede the writing of the library's modules: a definition generic in
  a type and its copies at each type are written differently, as are
  their callers, and the conversion of the second into the first is by
  hand. The parameters are sorts, checked opaquely and instantiated at
  elaboration as a module's are, so that the kernel's types stay
  monomorphic (the decision on layers), and a datatype's instances at
  equal arguments are one type
  ({ref "polymorphic-definitions"}[Polymorphic definitions]).
* Concrete syntax. Geb specifies its abstract syntax, rose trees, and
  not a concrete syntax. Source is written in the syntaxes of
  {citet RFC9804}[]: its canonical encoding and the transport encoding of
  it, for exchange, hashing and signing; its advanced encoding; and a Geb
  authoring profile, the advanced encoding with line comments, UTF-8 and
  line breaks in quoted strings, numerals as bare runs of digits, `&` as a
  token, and `?name` for the form `(hole name)`. All four read into one
  document type, which keeps comments and empty lines, and each printer is
  a section of its parser, so conversion among them preserves the
  document, and the four share code as far as their grammars allow
  ({ref "rfc9804-syntaxes"}[The syntaxes of RFC 9804]). Identifiers may
  be quoted atoms. A name beyond ASCII is quoted, and the reader keeps
  its bytes. The intended identifier convention is Unicode normalization
  form C. The strict printers write numerals and `&`
  quoted, `"0"` and `"&"`. A hole is the form `(hole name)` in every
  syntax, `(hole name T)` giving an expected type. The bootstrap sources
  use the authoring profile.
  In a quoted datum, an atom that is not a numeral contributes the leaves
  of its bytes to the list it is in, so `(quote (0 let))` is
  `(quote (0 108 101 116))`.
* Annotations. Every annotation of source is a decoration of the rose
  trees read: each node carries, beside its atom or list, a value of a
  decoration type, and the decorated trees form the cofree recursive
  comonad on the rose functor ({citet UustaluVene2011}[]), whose
  redecoration computes one decoration from another. The reader
  decorates each node with its trivia, the comment lines and the empty
  line before it, and a list also with the comment lines before its
  closing parenthesis; which definition a comment documents is a
  redecoration of the trivia into the vocabulary of annotations, a
  function of the trees read, outside reading and printing. The
  vocabulary is versioned and extensible, a field it does not know being
  kept. What changes elaboration is not a decoration: erasing every
  decoration leaves the elaborated core unchanged
  ({ref "documents-annotations"}[Documents and annotations]).
* Identity. A reference to a definition is, once content identity
  exists, a CIDv1 ({citet RatajBerjon2026}[]) in the definition's
  payload, of the codec `raw` until a code for Geb's blocks is
  registered, whose multihash ({citet BenetSporny2023}[]) is of BLAKE3
  ({citet OConnorAumassonNevesWilcoxOHearn2020}[]), multicodec `0x1e`
  in the table of {citet Multiformats2026}[], where its status is draft;
  a linker gives the kernel positions in place of the CIDs, so the
  kernel is unchanged; the version of the CID and the codes of its codec
  and its hash make
  every identifier self-describing, so a later hash or codec is a new
  identifier and not a new format. Names are decorations: the name a
  definition is declared under, and the name written at a reference to
  it, decorate the declaration and the reference, whose identity is the
  CID alone ({ref "content-identity"}[Content identity]).
* Layout. The formatter writes a list that fits on one line on it;
  otherwise the list's elements fill the first line while they fit, the
  parentheses that close after them included, and each remaining element
  begins a line of its own, indented past the list's opening parenthesis
  by two columns after an atom at its head and by one otherwise, none
  hung on the current line ({ref "source-documents"}[Source documents and
  the formatter]).
* Conversion. Until the bootstrap completes, no source is kept unchanged
  for its own sake: whatever is preferable is adopted everywhere, every
  source converted to it, and the languages admit exactly what the
  mathematics states, without implicit coercions or silent
  conversions.
* Modules. Code is organized in modules, block forms `(module M …)`
  independent of files and not reopened. A module's header is a
  telescope of parameters and imports in the order of their dependence,
  followed by an export list, which may re-export imported definitions; a
  block without one exports nothing. An import supplies every parameter
  of the module it imports, a parameter of the importer passing through
  any left open; `(import M)` brings names in unqualified, a clash being
  rejected, and `(import M as N)` qualified alone. Every definition in a
  module takes all of its parameters, a module's body being one structure
  over the context they form; declarations keep parameters of their own,
  supplied where they are used. A parameter may take a named telescope,
  an abbreviation of its entries, declared as `(interface I entries…)` and
  taken as `(parameter (m I))`, its entries then named `m.x`. A
  certificate of a proposition is taken as `(parameter (h P))`, `P` a
  statement that the elaboration of modules keeps as a datum, and is
  supplied by an import as the name of a theorem or of a hypothesis;
  theorems about a module with parameters are kept in the `proofs`
  document, and the step is merged after the datatype language's
  completion ({ref "proposition-parameters"}[Propositions as module
  parameters]). The rest of an enclosing body refers to the exports of a
  nested module without parameters of its own by qualified name, and
  uses a nested module with parameters through an import in a later
  module's header ({ref "modules"}[Modules]).
* Documentation. The markup of comments and documentation is Verso's,
  with the role `{name}` for Lean constants and a role `{geb}` for Geb
  definitions, and documentation renders as literate pages generated from
  Geb source, not as docstrings in the emitted Lean
  ({ref "documentation"}[Documentation]).
* Editor. The `geb` extension supplies the language services. A pinned,
  patched Mike's Paredit supplies structural editing. The parinfer fixture
  checks the formatter's output ({ref "editing"}[Editing]).
* Metalogic. The metalogic is the free topos with the inductive types
  the bootstrap uses, natural numbers and rose trees, and its
  equivalence with the free topos with a natural numbers object is
  proved in Geb. It is presented at once, as the initial model of one
  partial Horn theory of an elementary topos with the data objects
  ({ref "metalogic"}[The metalogic]), and no classical logic is an
  intermediate step. Kernel programs enter it through their translation
  into its internal language, the Mitchell–Bénabou language. Gödel's
  T over rose trees, the equational theory of the kernel's terms of
  every type, whose rules are the laws of a cartesian closed category
  with the data objects, since the kernel's programs have function
  types, preceded it, and its checker is retired
  ({ref "functional-relations"}[Functional relations and the checker of
  Gödel's T]).
* Stronger checkers. The bootstrap requires two: first the checker with
  a step of conversion to a normal form under named rules, the evaluation
  of primitives at literals a family of its rules, and second the checker
  of holes in proofs, admitted beside the first. During the bootstrap
  each is admitted by a proof in Lean that its soundness rests on that of
  the checker it is admitted beside, and by the proof in Lean that its
  transcription into Geb agrees with it; the proof in the metalogic
  follows the bootstrap ({ref "metalogic-and-checker"}[The metalogic and
  its checker]). The checker of shared certificates
  becomes a requirement only if measurement of checking or storing cached
  certificates calls for it, and is otherwise an early item after the
  bootstrap ({ref "the-next-phase"}[The next phase]). The checker of holes
  in programs is not a stronger checker: it checks no certificate, leaves
  the kernel's type checker unchanged, and is a tool of the Lean host,
  written in the suspending form with explicit work items and a budget.
  Its transcription into Geb, proved in Lean to agree, follows the
  bootstrap with the Geb-native refinement search, which shares its
  implementation ({ref "typed-holes"}[Typed holes]).
* Libraries. The prover's public contract is any checked certificate of
  the statement, behind an abstraction clients may check or cite but not
  inspect; exact agreement with the Lean prover is a milestone of the
  bootstrap, not a promise to clients
  ({ref "compatibility-contract"}[The compatibility contract]).
* Canonical. Canonical is a dependency of the package for experiments,
  removed once everything done or planned with it is written, or
  writable, in Geb ({ref "search-synthesis"}[Search and synthesis];
  `TODO.md` § Triggers).
* Artifacts. The compiler's image and, once the compiler emits Lean,
  the emitted Lean are committed as build artifacts. Continuous
  integration regenerates them and compares their bytes with the
  committed ones, so a change that leaves the compiler's source
  unchanged, of the seed, the host or the toolchain, leaves them
  unchanged.

## The seed boundary

The first host supplies Lean's compiler and runtime, allocation and
reclamation, arithmetic on natural numbers, and byte input and output
on files. A pinned toolchain and a small runtime are compatible with
self-hosting: once the compiler emits Lean, it compiles its own source
to Lean, which Lean's compiler continues to compile.

:::table +header
*
  * Component
  * Supplied by the seed
  * Written later in Geb
*
  * Values
  * Rose trees with natural-number labels, allocation
  * Representation selection and its optimizations
*
  * Execution
  * Kernel type checker and evaluator
  * Compilers and evaluators with the same observable behaviour
*
  * Definitions
  * Closed bundles and the validation of their references
  * Signatures, equation blocks, presheaf definitions, modules
*
  * Storage
  * The canonical codec, files, and later a hash binding
  * Reader, printer, dependency tools, content store
*
  * Logic
  * Soundness of the proof checker, in Lean
  * The proof checker, derived rules, proof construction
:::

The logical trust boundary is the kernel's rules together with the
Lean proofs about them. The execution boundary also includes Lean's
compiler and runtime: compiling a checker from a sound Lean definition
does not verify the machine code that runs it.

## Values and labels
%%%
tag := "values-and-labels"
%%%

The carrier is {name}`Geb.RoseTree` at natural-number labels. A label
is read as a bitstring through the rank and unrank bijection of the
value-representation chapter, which preserves empty bitstrings and
leading zeros; reading a label as an ordinary binary numeral would
lose them. Every other inductive type is presented as a set of rose
trees recognized by a kernel program.

Machine words are a representation, not a restriction on labels. In
Lean a natural number is a machine word when it fits and a
multiple-precision number otherwise, so the seed needs nothing beyond
`Nat`. A format with fixed-width tags reserves one tag value as an
escape to an arbitrary natural number; it is canonical only if the
escape is used exactly when the value does not fit, which in a byte
profile means that the escaped value is at least the reserved tag.
The escape applies to the labels of internal nodes as well as leaves.
Constructor meanings and arities belong to a versioned signature, not
to the untyped carrier; a signature of fixed arities presents
arbitrary branching through a list, spine or block encoding with a
proved conversion, never by restricting values. The list-based
constructor of {name}`Geb.RoseTree` does not give constant-time access
to a child, so wide nodes tabulate their children in an array. Long
labels need linear-time access to their words for scanning and
hashing, which a natural number does not expose; that is a reason to
change the physical representation when such workloads appear, not a
prerequisite of the bootstrap.

## Definitions, references and identity

A definition block follows the construction of
`Geb/Prototypes/Definition/`: terms of the free monad of the kernel's
signature, linked by Kleisli composition, and interpreted by
{name}`Geb.Definition.eval`. A block consists of a profile, its
imports, the layout of its exports, and its bodies; a reference is the
identity of a block together with a validated direction to one of its
exports; a body is a term over the profile's signature with explicit
slots for imports and parameters. At the bootstrap every block is well
founded: a body refers to imports and to exports earlier in the
block's order. Recursion is the kernel's fold, not self-reference, so
no guarded or cyclic blocks are needed before Geb compiles itself; a
loader rejects unresolved references, directions out of range,
mismatched interfaces and cycles.

The first executable environment is a closed bundle: a manifest of
definitions in dependency order, each referring to earlier ones by
their position in the bundle, a vertex in the sense of
`Geb/Prototypes/Definition/Vertex.lean`. A position identifies a
definition only within one frozen bundle, since an edit that inserts a
definition shifts its successors. Identity across edits is the digest
of a definition's canonical serialization. Three conventions are fixed
before the first image, because every digest will depend on them.

* One node kind carries every reference that leaves a definition. Its
  payload is a position before digests are introduced, a digest after,
  or the identifier of a builtin. The migration from positions to
  digests then rewrites that node kind alone, and the vertices inside
  each definition do not move, so annotations keyed by them survive
  it. References within a definition remain relative.
* Builtin identifiers are only ever added. A digest that mentions a
  builtin includes its identifier, so renaming one would change every
  such digest; Unison's [documentation on adding
  builtins](https://github.com/unisonweb/unison/blob/trunk/docs/adding-builtins.markdown)
  records the same constraint.
* A block with several members is hashed in its written order, and a
  member is referred to by the block's digest and a direction. An
  identity invariant under reordering the members would require a
  canonical order on cyclic graphs; Unison's hashing of mutually
  recursive definitions has an open defect of exactly this kind
  ([issue 2787](https://github.com/unisonweb/unison/issues/2787)).

The migration from positions to digests is a fold over the dependency
order, the shape of Git's
[conversion of a repository from SHA-1 to
SHA-256](https://git-scm.com/docs/hash-function-transition),
and it is safe because nothing without a digest has an identity to
preserve. It fails on a missing dependency rather than substituting a
placeholder, recomputes each digest before rewriting, and gives the
same result when run twice. Names, comments and per-node digests are
annotations kept in one table per bundle, keyed by vertex, never
inside a hashed object; at the migration a key splits into the digest
of the enclosing definition and a vertex inside it. The
value-representation chapter selects BLAKE3
{citep OConnorAumassonNevesWilcoxOHearn2020}[] and the repository's
survey of concrete syntaxes names SHA3-256; the decision on identity
reconciles them, BLAKE3 in the multihash of a CID, which names its
hash, so a later change of hash is a new identifier. A digest locates a payload and never creates
an equality: the checker compares validated contents exactly.

## Input and output

Kernel programs are pure. The host driver alone reads and writes
files, presenting each input file as a tree of byte labels and writing
each output tree back as bytes. The compiler is then a function from
input trees to output trees, and the host services are a fixed, small
set, to which primitives are added and never renamed. The first application
that selects its files needs explicit requests and results interpreted by
the Lean host. The step-bounded runner, planned with the second host
after the bootstrap, returns a value, an error or a resumable state on
exhaustion.

# Survey

The survey covers four questions: how other systems keep a seed and
check a fixed point, how small kernels grow in themselves, which
operational semantics the kernel should run on, and how small a proof
checker for the metalogic can be. Two more parts cover how source and
its annotations are kept and edited across changes of format, and how
holes in programs and proofs are reported and filled by search. A last
part maps the prior art in this repository and the experimental one.

## Seed images and fixed points

The bootstraps that remain maintainable keep a small interpreter in
the host and the compiler as an image the interpreter runs. OCaml
checks in the bytecode of its compiler under `boot/`, and its
`make bootstrap` target recompiles the compiler until it reports
["Fixpoint reached, bootstrap succeeded."](https://github.com/ocaml/ocaml/blob/trunk/Makefile).
Zig replaced its compiler written in C++ by a WebAssembly build of the
compiler and a translator from WebAssembly to C
([announcement](https://ziglang.org/news/goodbye-cpp/)). GCC compares
the object files of its second and third stages
([build documentation](https://gcc.gnu.org/install/build.html)), and
Lean's staged build states that the third stage "should always be
identical to stage 2" ([bootstrap
documentation](https://github.com/leanprover/lean4/blob/master/doc/dev/bootstrap.md)).
Urbit boots from a serialized noun, a pill, which "is a recipe for a
complete bootstrap sequence, starting with a bootstrap Hoon compiler as
a Nock formula" ([Core Academy, lesson
4](https://docs.urbit.org/build-on-urbit/core-academy/ca04)).

Two failures recur. A self-hosted system comes to need itself to be
built, and "once a system has been bootstrapped, features are often
re-implemented in terms of themselves, and the original, non-circular
code is deleted" {citep KelseyRees1994}[]. And an image that evolves
by self-modification loses the source from which it could be rebuilt,
as the Smalltalk images descended from Squeak did. The first is
addressed here by keeping the hand-written kernel sources and the
Lean evaluator as a permanent, independent route to the compiler's
image; comparing the image produced by that route with the image the
compiler produces from itself is diverse double-compiling
{citep Wheeler2005}[], the answer to {citet Thompson1984}[]. The
second is addressed by treating every image as a build artifact whose
source is committed.

Format changes are what force a bootstrap to be rerun: OCaml rebuilds
its seed when the bytecode format or the set of primitives changes,
and Lean when its object-file format changes. The image is therefore
a kernel term, not the state of a particular machine, so that no
selection among the machines that run it
({ref "choice-of-machine"}[The choice of machine]) can invalidate it;
it carries a version header,
and it shares no subtrees, compression being a separate outer layer.
Ribbit's compiler likewise emits trees without sharing, which keeps
its decoder small {citep YvonFeeley2021}[].

## Kernels grown in themselves

Ribbit's virtual machine is "roughly 150 lines of portable code", its
every heap object a rib of three fields, and one Scheme compiler
serves many host languages {citep YvonFeeley2021}[]. Squeak's virtual
machine is written in a subset of Smalltalk that excludes blocks,
message sending and objects, translated to C, and it also runs inside
Smalltalk as a simulator "roughly 450 times slower than the C version"
{citep IngallsKaehlerMaloneyWallaceKay1997}[]. Scheme 48's virtual
machine is written in Pre-Scheme, a statically typed subset of Scheme
compiled to C {citep KelseyRees1994}[]. These are the pattern for the
later reduction of the seed: the evaluator is written in a subset of
Geb and translated to the host.

Native accelerations of interpreted code need a binding and a check.
Urbit's jets bind native code to Nock code through labels registered
at run time, and its runtime can run both and compare them, reporting
a mismatch ([`jets.c`](https://github.com/urbit/vere/blob/develop/pkg/noun/jets.c));
its documentation describes jet hashes as "not as of this writing
actively used" ([jetting
guide](https://docs.urbit.org/build-on-urbit/runtime/jetting)). A
digest key goes stale with every edit of the accelerated code, so
during the bootstrap an acceleration is bound by position or builtin
identifier, proved in Lean to agree with the denotation of the term it
replaces, and run in a shadow mode that compares both; a digest key is
adopted once the accelerated code is frozen.

Categorical programming languages attach the recursion operations to
datatype declarations: {citet Hagino1987}[] defines datatypes by their
universal properties, and Charity's term logic exposes the folds and
unfolds they provide {citep CockettSpencer1995}[]. Geb's signature
declarations do the same, deriving the constructors, the recognizer
and the fold of a declared signature over the carrier.

Other systems separate the concerns this plan separates.
[GNU Mes](https://www.gnu.org/software/mes/) pairs a Scheme interpreter
written in C with a C compiler written in Scheme, so an interpreter
suffices to start running a compiler written in the new language.
[Idris 2](https://idris2.readthedocs.io/en/stable/tutorial/starting.html)
is written largely in Idris and bootstraps through a Scheme backend
that remains, as Lean may remain Geb's first backend.
[MetaRocq](https://github.com/MetaRocq/metarocq) develops the syntax,
metatheory, verified checker and erasure of Rocq as separate
components with separate correctness results, and
[Candle](https://github.com/CakeML/candle) is an implementation of HOL
Light with an end-to-end soundness theorem, whose classical logic Geb
does not adopt. The [tree-calculus
workflow](https://treecalcul.us/quick-start/) loads a compiler
represented as a tree and reads a lightweight notation, the workflow
that the triage arm of {ref "choice-of-machine"}[the choice of machine]
needs.

## Operational semantics
%%%
tag := "operational-semantics"
%%%

Four candidates run the kernel.
{ref "choice-of-machine"}[The choice of machine] fixes the interface
that they stand behind, and their comparison on the same programs
follows the bootstrap.

Environment machines. The Categorical Abstract Machine executes
categorical combinators, morphisms of a free cartesian closed
category, and was the first implementation of CAML
{citep CousineauCurienMauny1987}[]. The smallest machine with a
mechanized correctness proof has five instructions, `Var`, `Const`,
`Clos`, `App` and `Ret`, with a compilation scheme proved correct in
Coq for terminating and diverging evaluations alike (Section 9.2 of
{citet LeroyGrall2009}[]). A machine is derived from an evaluator by
closure conversion, transformation to continuation-passing style and
defunctionalization {citep AgerBiernackiDanvyMidtgaard2003}[], and a
datatype-generic, tail-recursive machine "guaranteed to produce the
same result as the fold" is verified in Agda
{citep TomeCortinasSwierstra2018}[], its frames being McBride's
dissections of the polynomial {citep McBride2008}[]. The kernel's
fold is a fold over a polynomial, so that construction applies
directly.

Tree calculus. The triage calculus has five reduction rules
{citep Jay2024CalculusCalculi}[], and the repository implements it
with an in-memory machine proved to agree with its reduction step
({name}`Geb.Triage.Machine.execute_eq_step`). Its carrier is the
unlabelled binary tree and its numerals are unary, so the kernel's
natural-number labels need either an encoding into trees or a native
acceleration for every arithmetic operation, and hand-written programs
need bracket abstraction, which is a compiler, before stage 0 can be
written in it.

Interaction combinators. Three symbols and six rules suffice to encode
any interaction system, and interaction nets reduce with the one-step
diamond property, so that every reduction to normal form has the same
length and the number of interactions is a cost independent of the
schedule {citep Lafont1997}[]. Their parallelism is the reason to
consider them. The symmetric variant, whose two annihilations both
connect auxiliary ports straight, is equally expressive and has a
relational semantics for which it is fully complete
{citep Mazza2007}[] {citep Mazza2009}[], a semantics against which a
read-back could be stated.

Evaluating λ-terms by optimal reduction needs Lamping's bookkeeping,
the oracle {citep Lamping1990}[] {citep AspertiGuerrini1998}[].
Without it, the abstract algorithm is sound and complete for the terms
typable in elementary or light affine logic, its duplicators indexed as
the typing assigns {citep BaillotCoppolaDalLago2011}[], and it is not
sound for System T: the simply typed term
`(λn.(n λy.(n λz.y)) λx.(x (x y)))` of base type reduces under it to a
cycle, which is no λ-term {citep CoppolaMartini2006}[]. That term uses
an iterator twice, once inside the argument of the other use, a
pattern that the kernel's folds at function type can form. Elementary
affine logic captures the elementary functions
{citep DanosJoinet2003}[], and System T defines functions that are not
elementary, so no elementary-affine typing certifies every kernel
program; typability is decidable {citep CoppolaMartini2006}[], so it
can certify programs one at a time. Duplication of first-order data is
not restricted. [HVM4](https://github.com/HigherOrderCO/HVM4) labels
its duplicators by their occurrences in a program's source, every
instance of a definition sharing its labels, not as a typing assigns,
so the theorem does not cover it, and it normalizes the twice
combinator applied to itself to three applications instead of four
([HVM4 issue 22](https://github.com/HigherOrderCO/HVM4/issues/22)).
Optimal sharing is also not efficiency: the cost of implementing the
parallel β-steps that optimal reduction counts is not bounded by any
elementary function of their number {citep AspertiMairson2001}[], and
closed reduction, which copies only closed terms and shares less, was
measured more efficient than optimal reduction in many cases
{citep FernandezMackieSinot2005}[].

Bend's first version, a high-level language, ran on HVM2, which adds
native agents for numbers to the combinators, emulating arithmetic by
Church or Scott numerals being too slow, and has a single duplicator,
sound only for programs in which no higher-order λ that copies its
variable is itself copied, an invariant it leaves to the source
language to check. Its paper
proposes an elementary-affine inference, with Lamping's bookkeeping as
a fallback about ten times slower, as future work
{citep Taelin2024}[].

The value-representation chapter records the state of the
interaction-net runtimes and their measurements: a fold over a tree of
$`2^{20}` leaves took about a second on HVM2 with sixteen threads and on
HVM4 with one, where Lean's compiled code folds at about 42 nanoseconds
per node. As a compilation
target, a net runtime needs its own contract: well-formedness of
graphs, interfaces, reduction, read-back, and preservation of the
source's observations. A tree can serialize a graph by storing node
and port references, and sharing, erasure and duplication in a net are
operational structure, distinct from the sharing of immutable pointers
in a rose-tree runtime. [HVM2](https://github.com/HigherOrderCO/HVM2)
and HVM4 implement different calculi with different interfaces, so each
is a separate target, pinned to a revision and tested before any step
depends on it. HVM4's repository carries no licence, nor does that of
the calculus it implements, so neither's code nor text can enter this
repository, only the published rules of the calculus, re-derived and
cited; HVM1 and HVM3 are licensed MIT, and HVM2 and both versions of
Bend Apache-2.0.

Ownership-based native code. Bend's second version, which succeeds the
first, runs on no interaction net, and gives up optimal reduction of
shared redexes for sequential code at native speed, flat memory and a
cost model a programmer can read {citep Taelin2026BendRT}[]. Its type
theory makes running code affine: a variable is used at most once
unless its type is of kind `Data`, whose values hold labels, pairs and
proofs of equality and no function, a list being of kind `Data` when
its elements are, and a definition calls itself only on smaller
arguments. Since the paradoxes of a type of all types and of datatypes
negative in themselves each copy a function, the theory admits both
and is consistent; termination and consistency are proved in one Lean
file, and the cost of evaluation has no bound, Ackermann's function
being typable {citep Taelin2026BendTT}[]. The runtime compiles a
program to one C file that runs sequentially, on threads and on a GPU.
Affinity makes the match that consumes a value the place that frees it,
so there is no collector; reference counts exist only for the types a
whole-program analysis finds shared, and an argument a callee only
reads is lent without a count. Parallelism is a fork of calls the
program marks, dealt to a fixed grid of task rings without work
stealing, on the program's promise, unverified, that its forks split
the work evenly. On one machine the sequential build runs within 0.8 to
1.5 times the time of the same programs written in C, sixteen threads
run 8.8 to 12.1 times faster than one, and a GPU runs up to 67 times
faster on uniform work and slower than sixteen threads on divergent
work {citep Taelin2026BendRT}[]. Its speed of compilation, as its
[README](https://github.com/bendlang/bend/blob/018751270e800bc222a93dad7f257083ee53a5f7/README.md)
states, is that of its checker, which checks in under a second files
that proof assistants take minutes over, while compiling to native code
through a C, Metal or CUDA compiler is slow and not incremental.

Its discipline, copying data and never a function, is the first stage
of the staged interaction system of
{ref "choice-of-machine"}[the choice of machine], stated as a type
system of the source language where that stage obtains it by
defunctionalization, and the folds the elementary-affine checker
rejects for reading their children's results twice are rejected by it
too. The Lean backend already has the memory half of the design, the
reference counting of Lean's runtime {citep UllrichDeMoura2019}[], and
the kernel's fold offers the fork: the results of a node's children are
independent of each other, so a fold may compute them in parallel. This
target needs no discipline on λ-values; the elementary-affine
decorations keep a target with optimal sharing available beside it.

Among the four, the evidence points to an environment machine as the
reference and to two parallel targets for measured parallel workloads:
ownership-based native code with forks over a node's children, and an
interaction system staged by how it duplicates λ-values, its first
stage duplicating none; the comparison of machines, after the
bootstrap, selects among them
({ref "choice-of-machine"}[The choice of machine]).

Each of the four is a particular machine, and none is
general over what a specification may ask of a machine. Interaction nets
reduce with the one-step diamond property, so that a net has at most
one normal form. Extended with McCarthy's `amb` they admit angelic and
infinity merge and do not thereby implement fair merge
{citep FernandezKhalil2002}[], and no total subset of the input-output
relation of fair merge is implemented by a finite network of components
with Hoare-monotone, limit-closed trace sets (Theorem 9 of
{citet PanangadenShanbhogue1992}[]); `docs/reflective-polynomial-evolution.md`
§ Fair merge and polynomial evolution states the scope of both results.
Type inhabitation, the problem of finding an expression of a given
type, is not particular in that way. In a dependent type theory it is
undecidable and corresponds to theorem proving and program synthesis
{citep NormanAvigad2026}[], such a theory encoding arbitrary
mathematical theorems {citep NormanAvigad2025}[], and a type specifies
a relation as it specifies a function. A sound and complete method of
search for inhabitants exists {citep Dowek1993}[], which Canonical
follows ({ref "holes-and-search"}[Holes and search]). The interface of
{ref "choice-of-machine"}[the choice of machine] is therefore
inhabitation, with the four as machines specialized behind it.

## The metalogic and its checker
%%%
tag := "metalogic-and-checker"
%%%

The free topos is the topos generated by pure intuitionistic type
theory, whose types include a natural numbers type and power types
and whose only primitive predicate is equality; its entailment
relation is indexed by a set of variables, which makes empty types
sound (Sections 1 and 4 of {citet LambekScott1980}[]). Every topos with
a natural numbers object has W-types {citep MoerdijkPalmgren2000}[], so
the free topos with the rose-tree object differs from the free topos
with a natural numbers object in what is primitive. That the two are
equivalent is to be proved in Geb; a bijection between trees and natural
numbers in sets does not prove it. The equivalence is a statement about
the syntax of two presentations: translations of their objects and
morphisms in each direction, and derivable isomorphisms between each
object and its translation back. Its proof is an induction on terms and
derivations.

The metalogic presents the free topos with the data objects directly, as
the initial model of a partial Horn theory ({ref "metalogic"}[The
metalogic]). The equational logic of the kernel's terms, whose judgments
are equations between kernel terms of a type under hypotheses, is a
variant of Gödel's T whose rules are the laws of a cartesian closed
category with list objects and a rose-tree object, since the kernel's
programs are terms of System T, whose types include function types (the
section on Gödel's T); its checker was implemented first, and is retired
({ref "functional-relations"}[Functional relations and the checker of
Gödel's T]). The kernel's types, function
types included, are objects of the metalogic, and the datatype
language's recognized types are subobjects of the type of trees there, cut out by
their recognizers.

A kernel program enters the metalogic by its translation into the
Mitchell–Bénabou language, compositional in the kernel's term formers,
whose soundness is a theorem in Lean: the translation of a kernel term
represents its denotation ({name}`Geb.FreeTopos.Translation.repC_term`),
so that an equation between kernel terms whose translation the checker
proves holds of their denotations at every represented value of its
context ({name}`Geb.FreeTopos.Translation.translation_sound`). The
translation need not be full or faithful: the free topos has arrows
between natural numbers that no System T term defines (below), and it
proves equations between programs that the kernel's equational logic
does not. A
proposition about kernel programs is therefore stated of their
translations and proved in the metalogic.

Relative soundness takes two forms. One checker is admitted beside
another of the same judgments when a Geb program translates each
certificate the first accepts into one the second accepts with the same
conclusion. The condition is a proposition about kernel programs under
the hypothesis that the first checker accepts, so both checkers are Geb
programs, the second the metalogic's checker written in Geb
({ref "logic"}[The logic]); it is proved in the metalogic,
about the programs' translations, by induction on certificates; the
checkers' results are functions of the context and the hypotheses, so
the proposition is stated of functions, and its induction hypothesis
covers the contexts and hypotheses of the premises, as the type
checker's preservation of types by substitution is proved (the section
on Gödel's T). During the bootstrap the proposition is proved in Lean of
the checkers written in Lean, and carried to their transcriptions into
Geb by the proofs of their agreement; its proof in the metalogic follows
the bootstrap (below). That a checker is sound, every certificate
it accepts valid, is a statement about the denotation of kernel terms,
which no kernel term computes (below); it is stated in the metalogic,
whose topos has System T's evaluator, and no checker proves itself
sound, which would prove its own consistency.

Each checker's rule set states typing, substitution, extensionality and
induction explicitly; the equalities of computation supply none of
them. Proof terms are explicit and finite, and a checker is not
required to decide equality of morphisms, to normalize programs, or to
search for proofs that a relation is functional. Propositions are not
executable Booleans in general. Three properties of the metalogic fix
its checker's rules:

* Sequents are indexed by their free variables, as Lambek and Scott's
  are, so that empty types are sound.
* There is no choice operator, since in a topos choice implies excluded
  middle {citep Diaconescu1975}[]. A topos has unique choice, so a
  functional relation is a morphism; descriptions are admitted only
  with a proof of unique existence.
* A subtype is a subobject: its inclusion is a monomorphism with no
  total map back from the base type. A retraction onto every inhabited
  subtype would decide every proposition $`p`: the subtype
  $`\{x : 2 \mid x = 1 \lor p\}` of $`2` is inhabited by $`1`, the
  retraction's value at $`0` is $`0` exactly when $`p` holds, and
  equality on $`2` is decidable.

Each checker is a fold over proof objects that computes each conclusion
from the premises' conclusions, trusting no stated conclusion;
{name}`Geb.Bootstrap.infer` is that pattern for a fragment of
computation equalities. Its soundness is proved in Lean by interpreting
types as Lean types, without `Classical.choice`, and the metalogic's,
where disjunction appears, is tested as well in a model that is not
Boolean, where a classical rule would fail.

Programs are weaker than the metalogic. The free topos has arrows
between natural numbers that no System T term defines, System T's own
normalizer among them, and not every recursive function is
representable in it (Proposition 3.7 of {citet LambekScott1980}[]). A
Geb program that evaluates kernel terms therefore takes a step bound,
and the host evaluator is the only total one; self-compilation is a
transformation of finite syntax and needs no total internal
evaluator. Extracting programs from proofs of totality is a later
concern, through a realizability topos over a combinatory algebra of
programs {citep Hyland1982}[].

A checker whose rules are explicit makes its certificates long, and two
systems answer that cost in opposite ways. Milawa's first checker,
Level 1, accepts only primitive steps; each later level accepts derived
rules of inference as single steps, up to Level 11, whose single step
replays a proof skeleton of its tactics. A command switches the kernel
to a new checker once the current one has accepted its fidelity claim,
that whenever the new checker accepts a proof, a Level 1 proof of the
same conclusion exists; the claim is proved through builders, functions
that construct the lower-level proof of a step, each with theorems that
the proof has the step's conclusion and that the lower level accepts it
(Sections 4.5 and 12.1 of {citet Davis2009}[]). The levels exist
because fully expansive proofs of the tactics' soundness were too large
to construct: one lemma's proof has 3681 megaconses and checks in 11440
seconds at Level 1, and 0.8 megaconses and 12.6 seconds at Level 11, and
the construction of a Level 1 proof of another exhausted 32 gigabytes
(Section 12.11 of {citet Davis2009}[]). Trusting Level 11 requires
trusting Level 1 alone, and the kernel, the switch included, is proved
sound down to the machine code that runs it {citep DavisMyreen2015}[].
Metamath Zero instead keeps its verifier fixed: the verifier and the
specification file are trusted, the proof file is untrusted input whose
format is designed to be checked fast, each term constructed once so
that equality is identity of references, an untrusted front end does
the search, and the proofs of other systems enter by translation
(Sections 1.4, 3 and 5 of {citet Carneiro2019}[]). CakeML applies its
verified compiler, a function in the logic of HOL4, to itself, and so
obtains a verified machine-code implementation of the compiler
{citep KumarMyreenNorrishOwens2014}[], a bootstrap inside a logic where
Geb's fixed points are a bootstrap outside one.

Geb takes both courses, in turn. During the bootstrap its checker is
extended in Lean, each extension proved sound there, and its
certificates are made compact as Metamath Zero's are, each term stated
once in a store and cited by its index: the certificates over a store of
shared terms and the checker that infers their typing
({ref "definitional-extensions"}[Definitional extensions and shared
certificates]) are checked by a Lean
checker proved sound there, not admitted. The developments that mix the
language's derivations with the combinators' certificates cite
certificates in their plain form
({name}`Geb.FreeTopos.Internal.checkDev`), and the proofs about programs
cite none, so the checker written in Geb decides the plain form, and
the shared form reaches Geb by admission rather than by a second proof
of agreement in Lean. Once the
metalogic's checker is written in Geb, Geb admits stronger checkers as
Milawa does, by relative soundness: the translation of a stronger
checker's certificates is the counterpart of Milawa's builders, and the
proposition proved about it in the metalogic is the counterpart of the
fidelity claim, which Milawa states as the existence of a Level 1 proof
and Geb as the translation's result. A stronger checker is stronger in
the steps it accepts, not in its theory: every conclusion it accepts is
one the metalogic derives, so its theorems are the metalogic's, and a
new principle is the other kind of extension (below). An admission adds
no proof in Lean
and nothing to what is trusted, which is why it is the course after the
bootstrap, when the rest of Geb is written in Geb. An admitted checker
is sound as far as the checker it is admitted beside: the proposition
holds of the programs' denotations by the translation's soundness at
the types of first order it is stated at, functions of data; and the
metalogic's checker written in Geb is sound through its agreement with
the Lean checker, which the checker in Geb ({ref "logic"}[The logic])
tests on valid and
malformed certificates and proves in Lean, of the Geb checker's
denotation, the counterpart of Davis and Myreen's proof that Milawa's
kernel is faithful to its logic. No checker proves
itself sound, which would prove its own consistency: Milawa's levels
prove their fidelity to Level 1, not its soundness, and the metalogic's
soundness proof stays in Lean.

Two kinds of extension differ. A derived definition, a derived rule or
a proof-producing tactic can be written in Geb and produce evidence
the existing checker accepts. A new foundational principle needs a
conservative interpretation into the checker's theory or an explicit
change of the theory: defining a data type of purported proofs does
not make them sound. The metalogic's rule set is therefore fixed before
mathematical proofs are migrated to it, and a migration from Lean checks
the logical strength and the universes it relies on, since a fixed
elementary-topos presentation does not internalize all of Lean's
universe-polymorphic mathematics.

## Source and its tools
%%%
tag := "source-tools"
%%%

A formatter that keeps comments reads them as data. The lossless syntax
trees of Roslyn and of rust-analyzer's rowan
([syntax trees](https://github.com/rust-lang/rust-analyzer/blob/master/docs/book/src/contributing/syntax.md))
keep comments and whitespace as items in document order rather than as
annotations of the nodes after them, as does
[rewrite-clj](https://github.com/clj-commons/rewrite-clj), on which the
Clojure formatters cljfmt and zprint are built; gofmt and ormolu keep at
most one empty line between items.

{citet RFC9804}[] specifies three encodings of S-expressions: a canonical
encoding, designed for hashing and signing; a basic encoding for
transport, which is the base-64 of the canonical one; and an advanced
encoding for people. It is an Informational RFC, not on the standards
track, and requires an implementation to support the first two, the
third being optional (§ 6). Its atoms are octet strings with optional
display hints, which an implementation may exclude (§ 8), and canonical
lengths count bytes. An advanced token is a letter or one of
`- . / _ : * + =` followed by letters, digits and those marks, so it
cannot begin with a digit, and a digit begins a length only when `:`,
`"`, `#` or `|` follows it. Quoted strings admit printable ASCII alone: a
line break or any other byte is escaped (`\n`, `\xhh`, `\ooo`) or
continued by a backslash before the break. The advanced grammar has no
comments (§§ 4, 7.1).

Two arrangements keep a program's annotations beside its code. In the
first, text is primary, comments are data in it, and the separation into
core and annotations is derived when reading, so that editors, diffs,
merges, reviews and searches need nothing new.
[Clojure's metadata](https://clojure.org/reference/metadata) does not
affect equality or hashes;
[Dhall](https://docs.dhall-lang.org/discussions/Safety-guarantees.html)
hashes a normal form without comments; and
[Yatima](https://github.com/argumentcomputer/yatima-lang-alpha)'s
`Term::embed` separates a nameless tree for the content identifier from a
tree of names of the same shape, and its `unembed` rejoins them and fails
when the shapes differ. Darklang returned from a structure editor to text
as the source of truth
([status update](https://blog.darklang.com/an-overdue-status-update/)).
In the second, core and annotations are two independently authoritative
artifacts, with text as a projection: Unison, Lamdu, MPS, and Unison's
design of 2019, not built, of comments keyed by a hash and a path
([unison#443](https://github.com/unisonweb/unison/issues/443)). They need
atomic updates, detection of stale annotations and coordinated merging.
Keys by path move under edits, as Go's comment map's do
([golang/go#20744](https://github.com/golang/go/issues/20744)); keys by
hash conflate structurally equal definitions
([unison#462](https://github.com/unisonweb/unison/issues/462)); Unison
drops comments inside terms when they are added to its codebase
([language reference](https://www.unison-lang.org/docs/language-reference/comments/),
[unison#6262](https://github.com/unisonweb/unison/issues/6262)) and
removed its metadata links
([unison#4574](https://github.com/unisonweb/unison/pull/4574)).

A content identifier names an algorithm and the bytes it hashes. A
multihash names an algorithm and a digest; it neither versions a schema
nor specifies the bytes hashed, and a CID also names the codec of the
block hashed ([IPLD primer](https://ipld.io/docs/intro/primer/)). Unison
separates names from identity, refers to a member of a recursive
component by the component's hash and an index
([hashes](https://www.unison-lang.org/docs/language-reference/hashes/)),
and pins a dependency in source by a digest literal, `#…`.

A language whose reader changes records the version a source is written
for, as Racket's `#lang`, Rust's editions and Go's `go` directive do.
Agda's parameterized modules abstract every definition of a module over
the module's parameters, and an import instantiates them
([Agda's module system](https://agda.readthedocs.io/en/latest/language/module-system.html)).
Isabelle's locales are parameterized by assumptions as well as by
constants, each interpretation discharging the assumptions
{citep Ballarin2014}[].

The following was determined for VS Code on 2026-09-29.

* Bracket pairs are coloured without an extension
  (`editor.bracketPairColorization.enabled`, the default since version
  1.67); brackets inside comments are skipped only when a TextMate grammar
  marks the comment as one
  ([bracket pair colorization](https://code.visualstudio.com/blogs/2021/09/29/bracket-pair-colorization)).
  A language configuration and a small TextMate grammar are declarative
  features and need no language server
  ([language extensions](https://code.visualstudio.com/api/language-extensions/overview)).
* [Mike's Paredit](https://marketplace.visualstudio.com/items?itemName=MikeDelmonaco.paredit)
  (`MikeDelmonaco.paredit`, MIT) extracts Calva's structural operations
  (navigation, selection, slurp, barf, raise, splice, transpose, wrap,
  kill), is independent of language, takes delimiters per language
  (`paredit.customDelimiters`) and reads the comment configuration of a
  language's extension. It had 29 installations.
  [strict-paredit](https://github.com/ailisp/strict-paredit-vscode)
  (`ailisp.strict-paredit` 0.3.1) fixes the languages it serves
  (`commonlisp`, `clojure`, `lisp`, `scheme`), and Calva's paredit serves
  Clojure only.
* The parinfer extensions (`shaunlebron.vscode-parinfer` 0.6.2 and its
  forks) fix their languages likewise. The library
  [parinfer.js](https://github.com/parinfer/parinfer.js), npm package
  `parinfer` 3.13.1, exposes `parenMode` and `indentMode` over whole texts
  and treats `[`, `]`, `{`, `}` as parentheses, `"` as a string delimiter
  and `\` as an escape, so atoms containing them break it.
* `sjhuangx.vscode-scheme` supplies a grammar and language configuration
  for `scheme`, and `pucelle.run-on-save` runs a command on saving a file.
  Whether `emeraldwalk.RunOnSave` can run commands of VS Code is not
  verified.

The following was determined on 2026-11-08, from the extensions'
repositories and the Marketplace's histories of their versions
(`vsce show`).

* Calva's paredit has had two implementations, and the two paredit
  extensions above descend one from each, sharing an origin but no
  implementation. The first, the standalone extension
  [calva-paredit](https://github.com/BetterThanTomorrow/calva-paredit),
  archived, wraps the library `paredit.js`; strict-paredit is a fork of
  it, described by its listing as classic strict paredit, and its release
  0.3.1 dates from May 2020. The second is built into Calva, in its
  [`src/cursor-doc/`](https://github.com/BetterThanTomorrow/calva/tree/dev/src/cursor-doc),
  the lexer, the model, the token cursor and the operations; Mike's
  Paredit extracts it, so that the patch of `editors/vscode/patches/`
  changes files Calva's implementation also holds. Mike's Paredit's
  release 0.2.1 dates from December 2025.
* `shaunlebron.vscode-parinfer`, by the author of parinfer, last released
  0.6.2 in June 2018; Smart Mode and the dimming of trailing parentheses
  were merged into [its repository](https://github.com/shaunlebron/vscode-parinfer)
  in August 2018 and not released by it. `eduarddyckman.vscode-parinfer`
  0.6.3, its only release, of November 2020, is published from the fork
  [duskpoet/vscode-parinfer](https://github.com/duskpoet/vscode-parinfer),
  whose one commit beyond the original's master raises the version, and
  its listing names the original's repository: it is a release of the
  original's unreleased master. Both depend on `parinfer` 3.12.0, the
  library `parinfer.js`, which `scripts/parinfer/` pins at 3.13.1, and
  both activate for a fixed list of languages (`clojure`, `lisp`,
  `scheme`, `racket`, `extempore`).

Paredit and parinfer are alternative models of editing the same balanced
text. Paredit's commands change the tree explicitly and keep parentheses
balanced by construction, whatever the layout. Parinfer infers while one
types, and depends on layout: Indent Mode infers parentheses from
indentation, so it changes the tree by design and is an operation of
editing, never a formatter; Paren Mode infers indentation from
parentheses and never changes the tree; Smart Mode chooses between the
two at each edit. Their invariant is that each
continuation line is indented beyond the innermost open parenthesis and
not beyond a parenthesis closed at the end of the line before
([parinfer](https://shaunlebron.github.io/parinfer/#mathematical-foundation)).
Paren Mode would serve as a formatter, but its equations are stated
properties, not proofs for a given grammar.

Tree-sitter is an incremental concrete-syntax parser that recovers from
errors ([introduction](https://tree-sitter.github.io/tree-sitter/)); it
helps selection and incomplete buffers independently of a language
server. VS Code offers no user-extensible tree-sitter highlighting,
having experimental grammars for a few built-in languages only
([vscode#50140](https://github.com/microsoft/vscode/issues/50140) is
open); [tree-sitter-vscode](https://github.com/AlecGhost/tree-sitter-vscode)
highlights with a supplied grammar through semantic tokens, and Neovim,
Helix, Zed and Emacs 29 use tree-sitter natively. tree-sitter-scheme is
licensed MIT. [efm-langserver](https://github.com/mattn/efm-langserver)
turns a checker on the command line into diagnostics, with a generic
client for VS Code. A language service needs source spans and structured
diagnostics, lookup of definitions, inferred and expected types, and the
obligations of holes
([language-server guide](https://code.visualstudio.com/api/language-extensions/language-server-extension-guide));
the protocol transports those services between a checker and an editor,
and does not store or rebuild annotations. Whether clojure-lsp reports
errors on `.geb` files is not verified.

## Holes and search
%%%
tag := "holes-and-search"
%%%

A hole of type `A` in a context `Γ` is a metavariable `u :: A[Γ]`
occurring as `clo(u, id_Γ)` {citep NanevskiPfenningPientka2008}[]. Their
Theorem 4.6 translates such a metavariable into an ordinary variable of
type `B₁ → … → Bₘ → A`, instantiation being substitution followed by β:
holes are lambda-lifted variables, and in a cartesian closed category a
term with a hole is a morphism out of the exponential `[Γ ⇒ A]`, by
functional completeness {citep LambekScott1986}[]. Hazelnut studies typed
editing states, incomplete terms included
{citep OmarVoyseyHiltonAldrichHammer2017}[]; Hazelnut Live assigns a hole
its type in checking mode (rule EAEHole), and filling commutes with
evaluation (Theorems 4.1 and 4.2) {citep OmarVoyseyChughHammer2019}[]. The
free Σ-monoid over presheaves on contexts characterizes metavariables,
metasubstitution being the monad's bind {citep FioreHur2010}[]
{citep FioreSzamozvancev2022}[]. An Isabelle proof state with subgoals
`ψ₁ … ψₙ` is the theorem `[ψ₁, …, ψₙ] ⇒ C`, the subgoals lifted over their
parameters, and admits nothing {citep Paulson1989}[], unlike an axiom
such as Lean's `sorryAx`. That a derivation with open subgoals is a
derivation under the hypotheses `∀Γ_h. φ_h` in a topos's internal
language follows from the rules introducing `⇒` and `∀`; a statement of
it in the literature was not located.

The universal property of the fold turns the synthesis of a recursive
function from examples into the synthesis of its non-recursive step
{citep Hutton1999}[] {citep FeserChaudhuriDillig2015}[]
{citep OseraZdancewic2015}[]. Equality saturation records explanations of
the equalities it derives {citep WillseyNandiWangFlattTatlockPanchekha2021}[].
cvc5's SyGuS interface restricts candidates by a grammar
([example](https://cvc5.github.io/docs/latest/examples/sygus-fun.html),
[SyGuS 2.1](https://arxiv.org/abs/2312.06001)). A topos interprets
existential quantification through images, without sections of every
epimorphism
([Borceux, *Some flavours of topos theory*, §§ 3.5, 4.4–4.5](https://www.uclouvain.be/system/files/uclouvain_assetmanager/groups/cms-editors-irmp/Lecture%20Notes.pdf)),
so a derivation of an internal existential statement is not an executable
witness.

SupGen searches by shared enumeration. Its mechanism, from its two gists
([60d3bc72](https://gist.github.com/VictorTaelin/60d3bc72fb4edefecd42095e44138b41),
[7fe49a99](https://gist.github.com/VictorTaelin/7fe49a99ebca42e5721aa1a3bb32e278))
and the public sources of [HVM4](https://github.com/HigherOrderCO/HVM4):
given a type, helper functions and equations between inputs and outputs,
the candidates form one term with a labelled superposition at each
choice; the interaction rules for applying and duplicating
superpositions share every computation independent of a choice; failed
tests erase branches; and a breadth-first collapse reads the survivors
back. This is pull-tabbing {citep Antoy2011}[] with the pruning of partial
candidates of Lazy SmallCheck {citep RuncimanNaylorLindblad2008}[], shared
under optimal reduction. SupGen's source is not published and HVM4 has no
licence; Bend 2, launched without it, states that it has no tactics or
proof search. Its reported speeds are not reproduced independently, and
its programs recurse through `Y`, so they need not be total. Material for
a bounded experiment exists:
[HVM3](https://github.com/HigherOrderCO/HVM3)'s
[enumerator of affine λ-terms](https://github.com/HigherOrderCO/HVM3/blob/fba2e9c82faf6e2f019c9ecea94c32f19a8b7820/examples/enum_lam_smart.hvm),
which bounds the depth of binding and the arity of application, and its
[type-directed enumerator](https://github.com/HigherOrderCO/HVM3/blob/fba2e9c82faf6e2f019c9ecea94c32f19a8b7820/examples/enum_coc_smart.hvm),
both needing adaptation of their discipline of contexts and grammar of
candidates to Geb; and the
[SupVM gist](https://gist.github.com/VictorTaelin/7ae3d262e4d0b80a4e8817a80f976a68),
a small evaluator in TypeScript for a stated subset of HVM, representing
correlated labelled choices by a map, which is neither a specification nor
a verification of HVM.

Canonical is a solver for type inhabitation in dependent type theory
{citep NormanAvigad2025}[]
([paper](https://drops.dagstuhl.de/storage/00lipics/lipics-vol352-itp2025/LIPIcs.ITP.2025.14/LIPIcs.ITP.2025.14.pdf);
talks by Chase Norman,
[1](https://www.youtube.com/watch?v=y6p0hHkabXs) and
[2](https://www.youtube.com/watch?v=Me7WFEvoksw)).

* Its format is that of the Logical Framework
  {citep HarperHonsellPlotkin1993}[] without universes, with let
  definitions carrying reduction rules.
* Every term is β-normal and η-long, with one constructor,
  `λ x̄. let ȳ := M̄. f Ā`, and the type of a symbol determines its arity.
* A search refines one metavariable at a time. It chooses a head from the
  metavariable's local context and creates fresh metavariables for the
  head's arguments, all at once, so that they may be refined in any order
  and a later argument, a proof for instance, can constrain an earlier
  one, the witness it is about.
* Terms carry explicit substitutions, so an equation between partial
  terms is found violated as soon as its head symbols differ, and the
  branch is abandoned.
* Metavariables with a rigid equation are refined first, as unit
  propagation in SAT.
* Iterative deepening bounds a measure it calls entropy, estimated from
  statistics of earlier refinements, and branches are searched in
  parallel.
* The algorithm is Dowek's complete method {citep Dowek1993}[] with this
  representation.
* On the Natural Number Game it proves 62 of 74 statements in 51 seconds
  in all, against 27 for Aesop and 45 for Duper, with shorter proofs.
* Its future work names forward reasoning and the invention of lemmas and
  tactics as absent. Canonical produces cut-free proofs.

Canonical-min {citep NormanAvigad2026}[] is a reference implementation in
185 lines of Lean
([repository](https://github.com/chasenorman/Canonical-min), cited here at
revision `72a24f13ec2e6ff3150e609cb5edbc70ef59a236`).

* Its type checker for dependent type theory runs in a continuation
  monad. Meeting an unassigned metavariable, the checker stores the rest
  of the check as a constraint on that metavariable, and continues the
  independent checks of other arguments (`judgment`); assigning the
  metavariable resumes it.
* The search is iterative deepening over assignments of heads, favoring
  rigid constraints and otherwise later arguments, and raising both a
  bound on the size of terms and a heuristic budget.
* On DTTBench, 31 problems from Lean's library needing β-reduction only,
  with a timeout of 60 seconds, it solves 31. Twelf solves 8, sauto 6 and
  Mimer 2.
* Its search is written with `partial` functions, so being Lean source
  proves neither soundness nor completeness of the search; and its tactic
  wrapper imports Canonical itself for preparing premises, translation and
  reconstruction of proofs.

Canonical is available under the MIT licence: the solver in Rust with the
Lean tactic ([Canonical](https://github.com/chasenorman/Canonical),
[CanonicalLean](https://github.com/chasenorman/CanonicalLean)), released
for each Lean version with precompiled libraries for three platforms, the
latest for Lean v4.34.0 on 2026-09-27. Outside Lean it reads a problem in
an undocumented JSON form. A mode for program synthesis, in which an
equation stuck on the major argument of a recursor counts as stuck rather
than violated (§ 3.3.1 of the paper), is absent from the released tactic.
A stuck check is not a failed one, `natRec z s ?n = z` becoming true when
`?n` is zero, so a search claiming completeness over its grammar keeps
stuck branches that remain viable. The paper's encoding of Lean (§ 4)
erases universes; it is not a foundation for Geb, whose final checker
stays the boundary of acceptance.

## Prior art in the repositories

The value model, its serialization and the definitions exist.
{name}`Geb.RoseTree` is the W-type of rose trees with its fold
{name}`Geb.RoseTree.elim`; `Geb/Prototypes/RoseTree/Spine.lean` proves
the serialization injective with a characterized recognizer; the
word-level codec of `Geb/Prototypes/RoseTree/Packed.lean` is tested
against it, not proved. {name}`Geb.Definition.encode` writes a term of
the free monad of a signature as a rose tree, injectively. The concrete
syntaxes of `Geb/Prototypes/ReadableSExpr.lean` and
`Geb/Prototypes/CanonicalSExpr.lean` are proved to round-trip, over
labels bounded by a fixed number rather than arbitrary natural numbers.

The experimental repository, in its `geb-lean/` and `geb-idris/`
subdirectories at revision `9c24f4727d3c6c34abece2174b04fd74e1ab37aa`,
uses binary trees throughout and self-referential inductive types
rather than W-types, so its modules are design references or
candidates for porting, not seed components.

* `LawvereGodelT` and its companions state a System T over natural
  numbers and binary trees with typed combinators and one-step
  reduction; the kernel's types and rules port from them.
* `Ramified/Soundness/` contains a simply typed λ-calculus with
  constructors, destructors and case over word algebras, with an
  evaluator proved sound: the closest existing model of the kernel's
  type checker and evaluator.
* `Binding/` implements de Bruijn terms as a free monad with renaming
  and substitution laws.
* `LawvereBTEq.lean` represents equality proofs as trees whose
  endpoints are computed from the proof, the format of the checker's
  proof objects.
* `FreeToposBT.lean` presents a free topos with a binary-tree object
  by combinators. Its equations do not force its subobject classifier
  to classify, since interpreting that object as the terminal object
  satisfies them, and its equalizers are restricted to base arrows; it
  is superseded by the partial Horn presentation
  ({ref "presentation"}[The presentation]).
* `InteractionNets.lean` evaluates Lafont's combinators with maximal
  parallel steps and no proofs; it is the starting point of the
  interaction arm of {ref "choice-of-machine"}[the choice of machine],
  after a well-formedness invariant for its
  graphs is stated. `InteractionExecution.lean` separates its
  polynomial machines and polling constructions from a translation of
  net graphs, and does not discharge that translation.
* `PLang/TreeCalcPrograms.lean` implements bracket abstraction by a
  fold over values, and `LawvereERKSim/Compiler.lean` translates
  elementary-recursive terms to register-machine programs; both are
  components to examine when writing the corresponding passes.
* In `geb-idris/`, `GebTopos.idr` contains finite constructor
  encodings, indexed expression signatures, their folds and checking
  algebras, specifications to port by use case.
* In `geb-idris/`, `Nock.idr` departs from the Nock specification in
  several rules and is not ported; `TreeCalculus.idr` relates
  natural binary trees to unlabelled rose trees.

The original Common Lisp implementation of Geb translated a simply
typed λ-calculus into categorical morphisms, the translation that a
later Geb compiler to categorical combinators repeats.

# The plan

Each part of the plan is marked by where it lives: the Lean seed, Geb
code, or a comparison whose output is a decision. Each section below
ends with an executable acceptance condition, and every part retains a
runnable fixture, the source that regenerates it, and its input and
output contract.

## Status

The state of every part of the plan is one of five:

* complete: constructed, and its acceptance met;
* in progress: begun and not complete;
* ready: not begun, and depending on no part that is not complete;
* waiting: not begun, and depending on a named part that is not
  complete;
* deferred: not begun, by a decision that names when it is taken up.

A section of the plan is complete when its acceptance is met; the parts
it leaves are listed beside it, each with its own state. The road map at
the head of the chapter marks its items by these states, and each
section below opens with a table of the states of its parts.

:::table +header
*
  * Section
  * State
  * What remains, and its state
*
  * {ref "kernel-in-lean"}[The kernel runs in Lean]
  * Complete
  * Nothing
*
  * {ref "choice-of-machine"}[The choice of machine]
  * Complete
  * The interface of a machine: decided. The first stage of the
    interaction-net arm, and the finite-net representation, confluence
    and graph refinement: complete. The elementary-affine decorations:
    complete in their checkers, their searches and the sources proper
    to the metalogic but for one step. The rest of the decorations, the
    first-stage benchmark harness, the later stages and the comparison
    of machines: deferred until after the bootstrap
*
  * {ref "definitions-and-images"}[Definitions and images]
  * Complete
  * The names of bound variables and comments: complete for kernel
    declarations; their correspondence through module and datatype
    elaboration remains. The hash binding:
    complete, in content identity
*
  * {ref "geb-grows-in-itself"}[Geb grows in itself]
  * Complete
  * The datatype language's completion
    ({ref "datatype-completion"}[The datatype language's completion]):
    complete
*
  * {ref "speed-and-second-host"}[Speed and a second host]
  * Complete
  * The second host and the interaction-net target: deferred until after
    the bootstrap, where they wait on the comparison of machines;
    accelerations: complete, of the environment machine and of the hash
*
  * {ref "content-identity"}[Content identity]
  * Complete
  * The freezing of the payload and of the format of identifiers:
    deferred until durable identifiers are published
*
  * {ref "authoring-compatibility"}[Authoring across bootstrap revisions]
  * Complete
  * Propositions as module parameters, the checking of the obligations
    their imports record and the theorems about modules with parameters,
    proved at each instance: complete; a theorem
    proved once over a module's parameters and instantiated by
    application at each import: deferred until after the bootstrap,
    where the metalogic's type variables translate sort parameters; the
    proofs the verification boundary requires: complete; fillings of
    holes searched against specifications: complete; the further requirements'
    other remainders, each with its contract stated and no remainder
    information a source supplies, and richer navigation and
    expression-level prose in the literate pages: deferred until after
    the bootstrap; a general Language Server Protocol interface and
    tree-sitter support: waiting on clients that need them
*
  * {ref "goedel-t"}[Gödel's T]
  * Complete
  * Nothing
*
  * {ref "metalogic"}[The metalogic]
  * Complete
  * The Mitchell–Bénabou language's completeness, the model of functional
    relations and the retirement of the checker of Gödel's T: complete;
    the checker and the translation written in Geb and the proofs of
    their agreement: complete; the prover, its tactics and the
    combinator prover written in Geb and the proofs of their agreement:
    complete; the stronger checkers the bootstrap requires: complete,
    the checker of holes in proofs and the checker with a step of
    conversion, the provers' bound fixed by the recorded measurement
    ({ref "conversion-continuation"}[Completing the checker with a step
    of conversion]); the base checker's
    evaluation in the checker written in Geb and the prover's reduction
    as compiled in the prover written in Geb: complete; the checker of
    shared certificates: deferred until after the bootstrap, unless
    measurement of the checking or storage of certificates calls for it
:::

The fixed points hold on images and on Lean. The seed builds the
stage-0 compiler, written in the kernel's syntax, and the stage-0
compiler builds the stage-1 compiler, whose expansion of the datatype
language is written in the datatype language and which also emits Lean;
each, run by the Lean
evaluator from its image, compiles its own source to that image. Built
by Lake from the Lean it emits from its own source, the stage-1
compiler emits the same Lean and the same image. The stage-1 compiler's
image and its Lean are committed, and continuous integration checks
every fixed point on every build.

The implementation changed the plan in these respects. The kernel's
terms and types are rose trees read directly, and its checker and
evaluator are one fold whose results are Lean closures, so no machine
other than Lean's is needed before the first fixed point, nor before
the bootstrap ends. The kernel gained lists, case analysis of lists and the
logarithm of a label, each for a cost measured on the bootstrap's own
programs. And the representation of rose trees tabulates a node's
children in an array, without which a fold over a wide node, such as a
file, takes quadratic time.

## The kernel runs in Lean
%%%
tag := "kernel-in-lean"
%%%

:::table +header
*
  * Step
  * State
*
  * The syntax, the type checker and evaluator, the primitives
  * Complete
*
  * The reader
  * Complete, with its printer and the retraction law
*
  * Acceptance
  * Met
:::

* Lean: the kernel's syntax. Terms and types are rose trees read
  directly, the label of a node naming its constructor, so a program
  is a value of the language and needs no separate syntax type: de
  Bruijn variables, abstraction over a domain type, application, the
  unit value, pairs and projections, quoted trees, a conditional on
  whether a label is non-zero, lists with their right fold
  ({name}`Geb.Kernel.foldrDen`) and their case analysis
  ({name}`Geb.Kernel.lcaseDen`), which the fold alone gives only in
  time linear in the list, the fold of trees, the fold whose step sees
  the node, and iteration at given result types, primitives and
  references by index; the types `T`, `1`, products, functions and lists.
  A tree is a label with a list of trees, and the fold's step receives
  the leaf of a node's label and the list of its children's results
  ({name}`Geb.Kernel.foldDen`), so the fold is the recursion of the
  carrier itself; the second fold's step receives the node itself and the
  same list ({name}`Geb.Kernel.paraDen`), so that a recursion needing a
  node's subtrees need not rebuild them from its results. Lists are in
  the kernel because a node is built from
  the list of its children: building a node one child at a time copies
  the children at each step, which on a node of many children, a file
  of bytes among them, takes quadratic time, while a list of children
  is built in linear time and tabulated once.
* Lean: the type checker and the evaluator are one paramorphism,
  {name}`Geb.Kernel.infer`, returning a term's type together with its
  denotation, or nothing when the term is ill-typed: `T` denotes
  {name}`Geb.RoseTree`, the fold denotes {name}`Geb.RoseTree.elim`,
  and a well-typed term denotes a Lean function
  ({name}`Geb.Kernel.Ty.den`). The evaluator agrees with the
  denotation by construction. The term is traversed once and its
  meaning is a Lean closure, so running a program is compiled Lean
  code rather than an interpretive loop.
* Lean: the primitives {name}`Geb.Kernel.prims`, on labels and
  children: a node's label, arity and child by index; a node from a
  label and a list of children, and the list of a node's children;
  arithmetic and comparison of labels; equality of trees; and the
  base-two logarithm of a label, without which a label's bit length
  would need as many steps of iteration as the label's value. The
  table is only extended, and its members are chosen by what the
  reader, substitution and the checker need.
* Lean: the reader. A program is a sequence of named definitions in
  S-expressions over lists of characters; names resolve to de Bruijn
  indices, references and primitives ({name}`Geb.Kernel.readProgram`),
  and the reader expands type abbreviations, abstractions over lists
  of binders and local bindings, which the kernel does not have, and
  numeral abbreviations, which name labels as an assembler's symbolic
  constants do and leave no trace in the terms read; the
  definitions are checked and evaluated in order
  ({name}`Geb.Kernel.load`), and the last is applied to an input tree
  ({name}`Geb.Kernel.runMain`). The printer writes a bundle in the readable
  syntax ({name}`Geb.Kernel.printProgram`), a variable as the name of its
  binder, `_d` for the binder at depth `d`, an abstraction with one binder
  and its type written structurally, an application of several arguments
  as applications of one, and a reference by the name of the definition it
  refers to. The printer is partial: it prints nothing for a term that
  is not well formed ({name}`Geb.Kernel.TermWf`), such as one with a
  variable or reference out of range, or for names of definitions that
  are repeated or would read back as something else
  ({name}`Geb.Kernel.namesOk`). The reader retracts it without
  hypotheses: what it prints for a term resolves to the term
  ({name}`Geb.Kernel.resolve_of_printTerm?`), and what it prints for a
  bundle reads back to the bundle
  ({name}`Geb.Kernel.readForms_printProgram`), and it prints every
  well-formed bundle ({name}`Geb.Kernel.isSome_printProgram`). The
  printer written in Geb, `bootstrap/printer.geb`, and the resolution of
  the reader written in Geb are proved equal to the Lean printer and
  resolution at every term and S-expression, so that the reader written
  in Geb inverts the printer written in Geb
  ({ref "the-next-phase"}[The next phase]).

Acceptance: a program written by hand in S-expressions is read, type
checked and run, with arithmetic beyond a machine word; ill-typed and
malformed programs are rejected. The examples of
`GebTests/Prototypes/Kernel.lean` meet it: factorial of thirty by
iteration, the size and mirror image of a tree by the fold, the reversal
of a list in linear time by the right fold, definitions
referring to earlier ones, and rejections of ill-typed, unbalanced,
unresolved and mistyped programs.

## The choice of machine
%%%
tag := "choice-of-machine"
%%%

:::table +header
*
  * Step
  * State
*
  * The interface of a machine
  * Complete
*
  * The design of the interaction-net stages
  * Complete
*
  * The first stage in Lean, its read-back proved to be the denotation
  * Complete
*
  * Finite nets, confluence across schedules, and graph-runtime refinement
  * Complete
*
  * The benchmark programs, run by the first stage's graph runtime
  * Deferred until after the bootstrap
*
  * The elementary-affine decorations
    ({ref "interaction-net-affine-certificates"}[Elementary-affine
    certificates])
  * Complete in the checkers, the searches and the sources proper to
    the metalogic but for one step; the rest deferred until after the
    bootstrap
*
  * The later interaction-net stages
  * Deferred until after the bootstrap
*
  * The other arms, the measurements across them and the selection
  * Deferred until after the bootstrap
*
  * Acceptance
  * Met
:::

The choice is of an interface and not of a particular machine. A
machine is given a type of the metalogic, in a context, and returns a
term of that type, which the checker checks: the interface is the
inhabitation of a dependent type. The types are those of the metalogic
presented as a signature of the Logical Framework, in which judgements
are families of types and rules are constants, so that an inhabitant
decodes to a derivation or a certificate
({ref "search-synthesis"}[Search and synthesis]). The evaluation of a
kernel program at an input is posed at the interface as the type of a
value with a derivation that the program's translation, at the input,
equals it; the proof of a statement is an inhabitant of the statement's
judgement; and the synthesis of a program is the inhabitation of its
specification.

The interface is chosen for its generality and not for a machine's
speed. Each candidate of the survey, an environment machine, the triage
calculus, an interaction system or native code, is a particular
machine, and the survey records what such a machine does not
implement, fair merge on interaction nets among it
({ref "operational-semantics"}[Operational semantics]). A type
specifies a relation as it specifies a function, and the interface asks
for any inhabitant. No machine is the most efficient at every type:
inhabitation is undecidable, and a complete search for inhabitants is
not an efficient evaluator. The interface therefore fixes what a
machine returns and leaves open how it is found, and a machine
specialized to a class of types stands behind the interface for that
class. For the values of kernel programs, those machines are Lean's on
the first host, the kernel's evaluator and the Lean that the compiler
emits, and after the bootstrap the machines compared below. A
specialized machine is admitted by a proof that what it returns
inhabits the type, as the first interaction-net stage's read-back is
proved to be the denotation, or by the check of each result, the rule
for every solver the bootstrap uses.

The general machine is a search for inhabitants. During the bootstrap
Canonical serves as one in experiment, on a fragment of the metalogic's
language as a signature of the Logical Framework, each term it returns
decoded and checked by the metalogic's checkers
(`Geb/Prototypes/LF/`, `lake exe lf-canonical`). The Geb-native
refinement search, the first item after the bootstrap, is its lasting
implementation ({ref "search-synthesis"}[Search and synthesis]).

Acceptance: the decision is recorded.

The comparison of the machines specialized to kernel programs follows
the bootstrap:

* The benchmark programs, written once in kernel S-expressions: a fold
  over a balanced tree of $`2^{20}` leaves, as the value-representation
  chapter measures; a comb and a node of many children; labels beyond
  a machine word; a reader over a megabyte of bytes; the kernel
  evaluator written in the kernel, with a step bound; a normalizer and
  type checker for simply typed terms; and the higher-order terms that
  probe the oracle-free fragment.
* The arms: an environment machine derived from the denotation, with
  fold frames given by dissections and a proof that it agrees with the
  denotation, and a bounded runner that resumes to the same result; a
  compilation of the kernel to the triage calculus by bracket
  abstraction, run by the repository's machine; native code with
  ownership-based memory and forks over the children of a node, the
  design of Bend's runtime {citep Taelin2026BendRT}[] grown from the
  Lean backend; and the interaction system below, at its first stage.
  Every result is compared with the denotation.
* Measurements: agreement, host lines, proof lines, steps and time per
  leaf, memory and its reclamation, and speedup with threads, one heavy
  process at a time. The selection of the reference machine for kernel
  programs and of the compilation targets is recorded in this chapter.

The comparison's acceptance: the measurements and the selection are
recorded.

The interaction-net arm is staged by how it duplicates λ-values, each
stage adding one family of agents whose correctness has a published
proof, and each program running at the highest stage it qualifies for
(the section on operational semantics gives the reasons):

1. The first-order kernel. A program becomes an interaction system of
   its own: its closures defunctionalized into first-order data with
   one agent that applies them, one agent for each occurrence of a
   fold, with a rule for each constructor
   {citep MackiePintoVilaca2009}[], and the nodes of rose trees as
   agents whose labels are attributes, which data and conditional rules
   admit with one-step confluence kept {citep Sato2024}[]. No λ-value is
   duplicated, only
   data, which a copying agent copies constructor by constructor, so
   every kernel program runs, and the work under a copied closure is
   repeated in each copy.
2. λ-values in the net, a function copied only once it is closed: a
   linear System T that iterates only closed functions is, under closed
   reduction, as powerful as System T
   {citep AlvesFernandezFloridoMackie2010}[]. This stage's proof of
   correctness is to be written; the other route to a machine for
   linear System T, a token machine of the geometry of interaction, can
   be exponentially slower than an environment machine on higher-order
   programs {citep AccattoliDalLagoVanoni2021}[].
3. Duplicators indexed by the depths of an elementary-affine typing,
   for the programs a typing certifies, which reduce with optimal
   sharing {citep BaillotCoppolaDalLago2011}[]; the other programs run
   at the second stage. The labels come from the typing: no result
   supports labels chosen otherwise, by the nesting of recursors for
   instance, and HVM2's single label fails on Church numeral two applied
   to itself {citep Taelin2024}[], a term the discipline types.
4. Superpositions of candidates, for searching certificates. The
   checker re-checks what a search returns, so a runtime without a
   proof of correctness costs a search completeness or time, never
   soundness. A search gains from sharing only with a checker that
   produces a rule's conclusion before checking its premises and reads
   each subtree of a certificate once, and with the labels forked at
   each child position of a node, siblings otherwise being entangled. A
   superposed term denotes a family of values indexed by assignments to
   its labels, as choice identifiers do in pull-tabbing
   {citep Antoy2011}[], and a correctness statement would say that
   collapsing its normal form returns that family, which no source
   states. Whether shared evaluation outperforms a lazy, pruning
   enumerator {citep RuncimanNaylorLindblad2008}[] is measured before
   this stage is built.
5. Realizers extracted from the metalogic's proofs, once the extraction
   of programs from proofs exists. They are untyped, so they run at the
   second stage:
   closed reduction evaluates them correctly and without optimal
   sharing {citep FernandezMackieSinot2005}[], and optimal sharing for
   them needs the oracle. Realizability over the geometry of
   interaction is established {citep AbramskyHaghverdiScott2002}[];
   whether closed nets under application form a partial combinatory
   algebra is not settled.

The first stage is constructed, and the stages after it follow the
bootstrap. The staged machine runs kernel programs. The metalogic's
terms are data that
its checker, a kernel program, reads, and are not executed, so no stage
needs optimal reduction of the metalogic, whose functions are not all
System T's. Nor does the kernel's strength bear on the machine's
correctness, which the first stage has for all of System T; an
elementary-affine discipline decides where the third stage applies.

The first stage's prototype in Lean is the interaction system of a
kernel program, a sequential reducer on the configurations of the
calculus of interaction nets {citep FernandezMackie1999}[], its names
allocated explicitly so that each step is a function, read-back at the
type of trees, and the theorem that for
every closed program from trees to trees and every input the reducer
reaches a normal form whose read-back is the denotation
{name}`Geb.Kernel.infer` assigns, by a logical relation between
configurations and denotations observed at trees. The finite-net
milestone establishes the one-step diamond property up to renaming of cells and wires, the
cells indexed by `Fin k` so that renamings are permutations and the
quotient is decidable: it extends the theorem to every schedule, by
{name}`Geb.InteractionNet.Graph.confluent`. A parallel runtime must
refine these permitted graph schedules.
De Falco's presentation of nets by partial permutations, with strong
confluence proved on paper, is the algebraic alternative to indexed
cells {citep DeFalco2010}[]. The graph-runtime milestone proves a
data structure in close correspondence with the calculus, as in
{citet HassanMackieSato2015}[], to refine the reduction of nets.

The first-stage implementation is in `Geb.Prototypes.InteractionNet`.
{name}`Geb.InteractionNet.Kernel.compile` translates the kernel to
first-order expressions, with source paths identifying recursion sites;
{name}`Geb.InteractionNet.Kernel.system` supplies the program's local
interaction rules. Closures and conditional thunks are constructor data,
and fans copy or erase their captured fields. The reducer allocates its
internal wire names explicitly and searches past inert equations.
{name}`Geb.InteractionNet.FirstOrder.system_rule_linear` proves that
every generated rule uses its boundary once and each internal wire twice;
{name}`Geb.InteractionNet.Kernel.run_wellFormed` proves the wire and
allocation invariants throughout execution. Erasure and copying of every
constructor value terminate in a continuation, by
{name}`Geb.InteractionNet.FirstOrder.reaches_erase` and
{name}`Geb.InteractionNet.FirstOrder.copy_realizes`.
{name}`Geb.InteractionNet.FirstOrder.evaluates_agent` composes the contextual
evaluations of an expression's children with its parent operation, following
the reducer's environment-copying and result-delivery phases.
A successful bounded run reaches a normal configuration
with the reported tree as its read-back. The execution tests cover
globals, copied closures, conditional selection, the kernel's recursors
and primitive edge cases.

The first milestone's acceptance is met.
{name}`Geb.InteractionNet.Kernel.level_simulation` relates every successful
evaluation and application in `Geb.Kernel.Eval` to contextual net execution,
including closures, lazy conditionals, globals, all recursors and primitives.
The evaluator's logical relation supplies the denotation assigned by
{name}`Geb.Kernel.infer`.
{name}`Geb.InteractionNet.Kernel.normalizes_of_infer` proves that every
accepted closed term from trees to trees, with successfully loaded globals,
reaches the canonical normal tree configuration on every input.
{name}`Geb.InteractionNet.Kernel.run_of_infer` gives a finite bound at which
the executable runner returns that denotation, and
{name}`Geb.InteractionNet.Kernel.result_eq_of_infer` proves that every
successful bound returns the same result.
{name}`Geb.InteractionNet.Kernel.run_of_load` specializes execution adequacy
to loaded globals.

The finite-net, confluence and graph-runtime milestones are complete in
Lean. Their shared foundation is a finite representation of cells,
ordered ports and wires, with an ordered
external boundary and equivalence under internal renaming. Closed wires
are retained. {name}`Geb.InteractionNet.FiniteNet` and
{name}`Geb.InteractionNet.PortNet.Iso` supply the representation and
boundary-preserving renamings. {name}`Geb.InteractionNet.Wiring.glued_perm`
proves that reordering a finite family of disjoint wire splices preserves
the surviving matching and the number of closed wires.
{name}`Geb.InteractionNet.PortNet.contractCommute` proves that disjoint
active-pair contractions commute up to an explicit boundary-preserving
cell renaming. Contraction also respects cell isomorphisms.
{name}`Geb.InteractionNet.Graph.diamond` establishes the strict diamond
for finite graphs modulo renaming, for rule tables permitting one
orientation of each interacting pair.
{name}`Geb.InteractionNet.Graph.confluent` joins arbitrary finite
schedules, and {name}`Geb.InteractionNet.Graph.terminates_of_normalizes`
proves that one normalizing schedule makes all permitted contraction
sequences terminate. The compiler simulation transfers the sequential
calculus's normalization theorem to graph execution, establishing both
termination and agreement of normal results for accepted programs.
The graph runtime stores partners in arrays, allocates replacement ports,
performs local splices and compacts the surviving endpoints.
{name}`Geb.InteractionNet.ArrayNet.contract_read` proves that these
operations preserve the matching invariant and read back to abstract
graph contraction with explicit cell reindexing.
{name}`Geb.InteractionNet.GraphRuntime.run_refines` proves that a
successful bounded run reaches a graph normal form, and
{name}`Geb.InteractionNet.GraphRuntime.run_eq_normal` identifies it with
any normal form reached by another schedule.
{name}`Geb.InteractionNet.GraphRuntime.halts_of_normalizes` guarantees a
successful finite run whenever the input graph normalizes. The default
scheduler follows principal wires to find candidate pairs; endpoint
compaction uses an inverse index table, and an endpoint's array position
and the endpoint at a position are read from tables of the cells' port
offsets and of their inverse, built once for each enumeration of a net's
ports ({name}`Geb.InteractionNet.finiteSigmaEnum_eq_finiteSigmaEnumFast`).
The cells surviving a contraction are numbered by their ranks, computed
from the two removed cells ({name}`Geb.InteractionNet.PortNet.remainingEnum`).
Rule assembly uses finite partner
arrays, cell labels are materialized after each contraction, and execution
stops at the first normal state.
These are executable prototype operations,
without a production-runtime complexity claim.
{name}`Geb.InteractionNet.Rule.toPortRule` compiles every linear textual
rule, including nested terms, and
{name}`Geb.InteractionNet.Config.toFiniteNet` assembles closed configurations.
{name}`Geb.InteractionNet.System.run_closed` proves that textual execution
preserves the two-ended wire condition needed for graph assembly.
{name}`Geb.InteractionNet.Kernel.graphRun` executes compiled kernel programs
through the partner-array runtime and reads their normal tree graphs.
Tree read-back is invariant under cell renaming; consequently
{name}`Geb.InteractionNet.Graph.readTree_eq_of_normal` proves agreement of
the tree observations of all normalizing graph schedules.
{name}`Geb.InteractionNet.Term.fragment_subst_wiring` proves that textual
substitution of arbitrary nested terms agrees with attaching their graph
fragments; the correspondence also preserves closed-wire counts.
{name}`Geb.InteractionNet.Config.substGraphAssemblyIso` extends this
correspondence to the assembly of complete substituted configurations.
{name}`Geb.InteractionNet.TermFragment.forestAttach_context_spec` proves
that the surrounding forest wiring can be attached before substitution,
with the same matching and closed-wire count.
{name}`Geb.InteractionNet.PortNet.contract_couple` proves that contraction
commutes with attaching a boundary matching, including closed-wire counts;
{name}`Geb.InteractionNet.Graph.reaches_couple` lifts finite schedules into
the same boundary context.
{name}`Geb.InteractionNet.Config.renameGraphIso`,
{name}`Geb.InteractionNet.Config.toFiniteNet_perm` and
{name}`Geb.InteractionNet.Config.swapGraphIso` establish invariance under
injective wire renaming, equation permutation and equation reversal.
{name}`Geb.InteractionNet.Config.graph_normal_of_equations_eq_nil` proves
that equation-free textual results compile to graph normal forms.
{name}`Geb.InteractionNet.Kernel.graphFinal_readTree` proves that the
whole-net reader recovers every represented kernel tree from its compiled
final configuration, including the complete-cell-coverage and closed-wire
checks. {name}`Geb.InteractionNet.Kernel.graphFinal_normal` identifies these
compiled results as graph normal forms.
{name}`Geb.InteractionNet.System.graph_step_of_contract_mem` proves that a
successful textual agent contraction exposes a step in the compiled graph,
in either orientation and regardless of equation order.
{name}`Geb.InteractionNet.Rule.instantiateCellEquiv` identifies an
instantiated rule's cells with its original cells and one copy of each
argument's cells; the correspondence preserves their symbols.
{name}`Geb.InteractionNet.Config.elimination_cells` proves the corresponding
allocation fact for wire elimination: its substitution retains the
remaining context's cells and inserts the replacement's cells once.
{name}`Geb.InteractionNet.Config.eliminationLeaf_matching` identifies the
resulting named-leaf matching with the source matching after removing the
eliminated name's two endpoints.
{name}`Geb.InteractionNet.Config.elimination_graph_iso` proves that
textual wire elimination preserves the complete represented graph,
including its ordered interface, cell symbols and closed-wire count.
The proof cancels the variable extensions in the substitution forest and
identifies the resulting root and named-wire matchings.
{name}`Geb.InteractionNet.Config.agentPairGraphIso` decomposes a head
interaction into its active pair, argument forest and unchanged context.
{name}`Geb.InteractionNet.Config.agentPairResultIso` identifies contraction
with inserting the rule graph at the exposed argument roots.
{name}`Geb.InteractionNet.Config.interaction_leafWiring` proves that textual
instantiation retains the source named wires and adds exactly the internal
rule wires. {name}`Geb.InteractionNet.Config.interactionForest_wiring` and
{name}`Geb.InteractionNet.Config.interactionForest_loops` identify the
instantiated forest with graph joining, and
{name}`Geb.InteractionNet.System.interaction_graph_step` proves that graph
contraction reaches the complete compiled textual result.
{name}`Geb.InteractionNet.System.reaches_graph` lifts every finite textual
execution to graph execution, including wire elimination, both rule
orientations and equation reordering.
{name}`Geb.InteractionNet.System.graph_terminates_of_reaches` proves that
reaching an equation-free textual result makes every graph schedule from
the compiled input terminate.
{name}`Geb.InteractionNet.Kernel.graph_normalizes_of_infer` applies this
simulation to every accepted closed tree-to-tree term with successfully
loaded globals, reaching the canonical graph of its checked denotation.
{name}`Geb.InteractionNet.Kernel.graph_terminates_of_infer` proves that
every graph schedule from the compiled application terminates, and
{name}`Geb.InteractionNet.Kernel.graph_result_eq_of_infer` proves that
every reachable normal graph reads back that denotation.
{name}`Geb.InteractionNet.Kernel.graphRun_of_infer` supplies a finite bound
at which the partner-array runtime returns the denotation;
{name}`Geb.InteractionNet.Kernel.graphRun_result_eq_of_infer` identifies
the result of every successful bound with it.
{name}`Geb.InteractionNet.Kernel.graphRun_of_load` specializes graph
execution adequacy to loaded globals.

Acceptance of these milestones is met: the diamond theorem on
well-formed nets up to renaming, the corresponding termination and
read-back result for permitted schedules of compiled programs, and the
graph reducer's refinement and read-back theorems are proved. The
comparison of machines, the production runtime and the later stages of
function sharing are deferred until after the bootstrap.

### Continuing the interaction-net development
%%%
tag := "interaction-net-continuation"
%%%

The development continues after the bootstrap. Its next
proof-development milestone is stage 2, functions
represented directly in nets and copied only when closed. The
first-stage acceptance above is complete; there is no remaining
first-stage simulation, confluence or runtime-adequacy theorem to finish
before starting it. Stage 2 can be developed in Lean using the existing
kernel and graph infrastructure, before the machine comparison and
without elementary-affine certificates. Its implementation and
correctness proof remain to be written.

The sequence has two parts. The proof development proceeds from the
completed first stage to closed-function nets, then to certified
elementary-affine sharing. Measurement of the first stage can proceed
alongside those proofs; the comparison of machines precedes the
production runtime and compiler target. Superposed certificate search
has a separate measurement condition, and extracted realizers wait on
the extraction of programs from proofs.

#### Stage 2: closed-function nets
%%%
tag := "interaction-net-stage-two"
%%%

The settled semantic requirement is the closed-reduction discipline
described above: λ-values occur in the net, and copying a function is
permitted only once it is closed. The first-stage compiler remains the
executable reference, with its defunctionalized closures and repeated
work under copies. Stage 2 requires neither elementary-affine typing nor
an optimal-sharing theorem. Its target covers the kernel's higher-order
programs, including its primitives, recursors and loaded globals, with
observable results at trees as in the first-stage adequacy theorem.

Begin the Lean development in this order:

1. Specify the function representation, its binding and closedness
   invariant, and the permitted reduction rules. Settle the agent
   signatures and ordered ports by writing and checking the rules.
   The precise λ-agent encoding, representation of binding, and method
   of ensuring that a function is closed are open implementation
   choices. A well-wired graph alone does not establish that a λ-value
   is closed: {name}`Geb.InteractionNet.Config.Closed` states that each
   wire name occurs twice, not that a function has no free variables.
2. Establish compatibility with the generic rule interfaces before
   building the compiler. Textual rules must satisfy
   {name}`Geb.InteractionNet.System.Linear` and
   {name}`Geb.InteractionNet.System.Oriented` to use the existing
   textual-to-graph simulation. The current orientation contract also
   excludes rules between two identical symbols, since a rule's
   reverse orientation must be absent. If the selected encoding needs
   such interactions, extend that interface and its confluence proof,
   or justify a compatible encoding, before relying on the existing
   graph theorems. The encoding must implement the stated
   closed-reduction semantics.
3. Compile kernel terms to the new system and prove a contextual
   simulation relating function application, data copying and erasure,
   primitives, recursors and globals to the kernel denotation. Prove
   that the closedness invariant is preserved and that the permitted
   evaluation reaches the represented result. A successful bounded
   example is not the normalization theorem.
4. Transfer normalization and read-back to graph execution and the
   executable runtime. The acceptance target is the stage-two analogue
   of {name}`Geb.InteractionNet.Kernel.graph_normalizes_of_infer`,
   {name}`Geb.InteractionNet.Kernel.graph_terminates_of_infer`,
   {name}`Geb.InteractionNet.Kernel.graph_result_eq_of_infer` and
   {name}`Geb.InteractionNet.Kernel.graphRun_of_infer`: every accepted
   closed tree-to-tree application with successfully loaded globals
   has a normalizing graph execution, every permitted schedule
   terminates, every normal result reads back the checked denotation,
   and the runtime returns it at some finite bound. Every successful
   bound must agree, including applications of loaded globals.

#### Reusable proofs and implementation constraints

The first-stage development supplies the following interfaces and
proof decomposition for subsequent stages:

* The compiler simulation is generic over linear, oriented textual
  systems. {name}`Geb.InteractionNet.Config.eliminate_graph_eq`
  identifies wire elimination with no graph step;
  {name}`Geb.InteractionNet.System.interaction_graph_step` identifies
  agent interaction with a graph contraction to the complete compiled
  target. {name}`Geb.InteractionNet.System.reaches_graph` composes
  these cases. A textual step and a graph step therefore need not
  contribute equally to a step count.
* Compare complete nets, preserving the ordered external boundary,
  cell symbols, wire matching and closed-wire count. The active-pair,
  argument-forest and unchanged-context decomposition separates cell
  allocation from the wiring proof. Comparing only the interacting
  pair or its boundary leaves the surrounding graph unaccounted for.
  Wire renaming, equation reordering, equation reversal and allocation
  counter changes already have graph-invariance lemmas; reuse them
  when transporting a local rule into the scheduler's selected context.
* Establish one execution to a canonical graph-normal result and prove
  its read-back. {name}`Geb.InteractionNet.Graph.terminates_of_normalizes`
  then transfers termination to all schedules under the graph diamond
  theorem, and confluence identifies their normal results. The
  whole-net tree reader also checks complete cell coverage and absence
  of closed wires. Confluence alone supplies neither a normalizing
  execution nor agreement with the kernel denotation.
* Once the rule-system hypotheses hold, use
  {name}`Geb.InteractionNet.GraphRuntime.run_refines` and
  {name}`Geb.InteractionNet.GraphRuntime.halts_of_normalizes` for the
  executable array runtime. Its matching-invariant and contraction
  proofs are independent of the first-stage closure encoding. A new
  runtime representation or scheduler must establish its own
  refinement and progress properties against these abstract graphs.

The source entry points are
`Geb/Prototypes/InteractionNet/KernelGraphAdequacy.lean` for the
acceptance theorem,
`Geb/Prototypes/InteractionNet/ExecutionGraphSimulation.lean` for
lifting textual executions,
`Geb/Prototypes/InteractionNet/PortSystem.lean` for the rule contract,
and `Geb/Prototypes/InteractionNet/GraphRuntimeAdequacy.lean` for
runtime refinement. The new rules and proof obligations belong in
literate modules under `Geb/Prototypes/InteractionNet/`, with
execution examples under `GebTests/Prototypes/InteractionNet/`.
Check the axiom linter on both the library and its tests: compiling a
test does not establish that its inferred instances are constructive.
`GebTests/Prototypes/InteractionNet/CompilerGraph.lean` explicitly opens
the `FinEnum` scope for that reason. Documentation validation includes
both the literate site and the Bootstrap manual, so their accounts of
acceptance stay consistent.

#### Parallel work and later stages

The first-stage benchmark harness is an independent development task.
Use the kernel S-expression programs and measurements specified at the
start of this section, comparing every result with the denotation.
Begin with representative folds, copying and higher-order applications
through {name}`Geb.InteractionNet.Kernel.graphRun`; retain the full
cross-machine comparison as the acceptance condition of the comparison
of machines. Run heavy measurements one at a time. The comparison uses
stage 1 and need not wait for stages 2 or 3. Its schedule is after the
bootstrap and before the second host: kernel-term images and the Lean
evaluator support the bootstrap on the first host.

The other separate task is the elementary-affine decorations: the
per-use inference, the rewriting of folds and the certificate checker,
specified below with their states. These prepare stage 3 alongside the stage-two net
development. Stage 3 itself additionally needs its duplicator rules
and correctness proof, including soundness of the native-data-copying
exemption. Decorations determine duplicator depths; neither arbitrary
depth labels nor an unverified exemption establish optimal sharing.
Programs without a certificate use stage 2. The decoration search that
full self-hosting requires is written in Geb.

The production runtime and the compiler written in Geb follow the
comparison of machines ({ref "speed-and-second-host"}[Speed and a
second host]). The proved partner-array implementation supplies a
reference and refinement target. Storage, reclamation, scheduling and
parallel execution are engineering decisions to make from measurements;
the present correctness results assert no production complexity or
thread speedup. A compiler written in Geb that emits the selected
interaction system is separate from the existing Lean prototype
compiler. The selected runtime must be pinned to a revision and tested
before use in the bootstrap.

Stage 4 remains conditional on comparing shared certificate search
with a lazy, pruning enumerator. It requires the checker access
discipline and label-indexed family semantics stated above; checking a
returned certificate protects soundness but does not prove search
completeness. Stage 5, extracted realizers, waits on the extraction of
programs from proofs;
the question whether closed nets under application form a partial
combinatory algebra is still open. Neither stage is a prerequisite for
the recommended stage-two development.

### Elementary-affine certificates
%%%
tag := "interaction-net-affine-certificates"
%%%

Elementary-affine typability was measured on the programs by
`scripts/eal/eal.py`, over the definitions `lake exe geb-defs` writes
from an image, with an inference in the style of
{citet CoppolaMartini2006}[], linear constraints on the numbers of boxes
solved by an SMT solver, and with first-order data exempted from the
discipline, since duplicating data duplicates no λ-value. The programs
measured are the stage-0 and stage-1 compilers and the metalogic's
program, its checker, translation, prover, tactics, combinator prover,
printer and checker of decorations. Checked one at a time, each reference to a definition
taking a decoration of its own, every definition that fails, among them
the type checker `typeIn` and the resolver `resolve`, is a fold at pairs
of a subtree and a function whose step reads the list of its children's
results more than once, contracting a list of functions. A step that
reads the list once contracts none, and on folds into functions of an
argument is typable in some forms only: a step that applies the first
child's function by case analysis, or that composes the children's
functions into one by a right fold and returns that function, is
typable, and a step returning a closure over the argument that loops
over the children's functions is not, the right fold's list of functions
needing a box that the closure's body cannot give it.
`scripts/eal/examples.defs` holds the four shapes. The serializer's
`treeBits` instead iterates over a work list of trees, first-order data,
bounded by a fold counting the nodes. Typing a whole program with one
decoration per definition fails for each program, so a program's typing
needs a decoration per use of a definition. With a decoration per use, each use
constrained by the decorations the used definition admits, its
constraints projected onto the numbers of `!` of its type by quantifier
elimination, more definitions fail than one at a time, each contracting
a list of functions that a definition it refers to reads more than once:
a fold whose step is a definition of its own reading its children's
results more than once; a fold whose step passes its children's results
to such a definition, as the stage-1 compiler's `synIn` passes them to
`synList`; and a list of pairs of data and functions threaded under a
fold, which the normalizer's rules avoid by being first-order data. An
iteration fails per use where its step applies the previous iterate both
directly and in the step of a fold, as a reduction applies it to each of
a node's children: a use under the fold needs one `!` more than the
iterate's type has. An iterate applied to lists of arguments, once to the
concatenation of the arguments of every element of the list, is applied
under no fold, and an iteration in that form is typable, which is the
form of the prover's reduction `evalK`. An iteration of a constant number
of levels is also a fixed composition of its step, each use of the step
decorated separately, which is the form of `typers`. The
exemption is not proved sound for a net machine; the third stage needs
it, and the first two need no typing.

After the bootstrap, whose end point does not require it, the
bootstrap's programs, its compilers, checkers and prover, and its
reader and printer once they are written in Geb, are to be made
typable in this discipline, first-order data copied natively and the
fold whose step sees the node among the primitives that copy it, so that
the third stage can run them with optimal sharing. A program's
decoration is a certificate. A search finds it and is not trusted, and a
checker checks it and is, which is the rule for every solver the
bootstrap uses: `scripts/eal/eal.py` is a search, with z3 as its
solver, `bootstrap/affine-search.geb` is a search with none, and checking
a decoration is checking linear inequalities between given numbers, which
needs no solver. The steps, the first four
in order of dependence, the fifth depending on no step that is not
complete:

1. Complete. A decoration per use of a definition, each use taking a
   fresh copy of the linear constraints that describe the definition's
   decorations, all of which the constraints on its simple principal type
   schema yield {citep CoppolaMartini2006}[], constructed in
   `scripts/eal/eal.py`, which copies them projected onto the numbers of
   `!` of the definition's type; and a checker of decorations specified
   in Lean, constructed as {name}`Geb.Affine.check`, which reads the
   certificates the search writes (`--certificate OUT`): each a list of
   instances, a definition's term decorated with its depths in boxes and
   the numbers of `!` of its types, a reference naming the instance it
   uses and the boxes it is placed under, so that a definition used at
   several decorations has an instance of each.
2. Complete in the sources proper to the metalogic, but for the
   conversion checker's step at the application of a theorem; that step
   and the compilers' sources are deferred until after the bootstrap.
   The rewriting of the definitions the search rejects,
   alone or per use, each reading a list of functions more than once in one of the
   shapes above; `scripts/eal/eal.py --explain NAME` names a
   definition's contraction, and a definition rejected per use is
   reported with the definitions it conflicts with, among which the
   rewriting may fall. A rewriting of the
   metalogic's own sources changes the program that `GebMirror.Metalogic`
   mirrors, so the mirror is emitted again (`scripts/bootstrap.sh`), its
   loading checked, and the agreements under
   `GebTests/Prototypes/FreeTopos/Agreement/` repaired; the prover's
   derivations, and so the stored certificates, are unchanged. The sources
   holding them are constrained by different work:
   * Complete: `check` in `bootstrap/free-topos/derivation.geb`, which
     has the base checker's evaluation
     ({ref "base-checker-evaluation"}[The base checker's evaluation]).
     It is the paramorphism whose result at a node is one function, the
     rewriting or the proving selected by a mode, so that a premise's
     result serves both from additive branches; its step takes the list
     of the premises' results apart once, into the first three, which
     every rule but a congruence and the application of a theorem reads,
     and composes them into one function at those two. The search
     accepts it with a decoration per use; the agreement
     (`check_fast_eq` in
     `GebTests/Prototypes/FreeTopos/Agreement/Derivation.lean`) is
     proved again of that form. The fold the evaluation adds to
     `language.geb` is typable.
   * Complete: `occurs` in `language.geb`, `term` in `translation.geb`,
     `isRename`, `matchTerm` and `uses` in `prove.geb`, and `occRewrite`
     and `abstractTerm` in `tactics.geb`, all under
     `bootstrap/free-topos/`. Each step composes its children's functions
     into one by a right fold and returns the closure that applies it,
     rather than a closure that reads the list of the children's
     functions; a child's position and the node's data give what the
     composition passes the child (`childBound`, `anyBound`). The search
     accepts them with a decoration per use.
   * Complete: `pcheck` in `partial-horn.geb` and `trav` and `compile` in
     `language.geb`, under `bootstrap/free-topos/`, and `printTerm` and
     `termWf` in `bootstrap/printer.geb`. Each is a paramorphism whose step
     branches on the node's label and number of children outside its
     closures; a branch reads the first children's functions by taking the
     list apart once (`cvThree`, `pcTwo`), or composes all of them into one
     by a right fold (`cvAll`, `pcAll`, `travStep`), a child's position
     giving the argument the composition passes it. The search accepts them
     with a decoration per use.
   * Complete: the reduction `evalK` in `bootstrap/free-topos/prove.geb`,
     which applies each level of its recursion to lists of jobs
     (`evalB`, `evalStepB`). A job's state (`St`) is first-order data:
     the jobs it waits for, and what it does with their results. A level
     runs five rounds (`stRound`), the most that head reduction and the
     reduction of a node's children need, each applying the level below
     once to the concatenation of the jobs every state waits for and
     advancing each state by its results, so that the recursion is
     applied under no fold; a job of the depth that reduces nothing
     stands for a subterm left unreduced. The search accepts it with a
     decoration per use. The agreement
     (`GebTests/Prototypes/FreeTopos/Agreement/Prove.lean`) is in two
     parts: a level is the image of a function of its jobs (`evalB_eq`),
     and that function's rounds are the step of
     {name}`Geb.FreeTopos.Internal.evalK` (`stStart_eq`), so that the
     depth of recursion it is given means what it means in Lean.
   * Complete: `withWeakHyps`, `withImpElim`, `byInstsOnce`, `byAutoT` and
     `byAutoC` in `bootstrap/free-topos/tactics.geb`. A rule of the
     normalizer is first-order data, the matching of a prepared theorem's
     pattern computed where the rule is tried, which guards it by the
     pattern's root. `withWeakHyps` collects what each cut contributes in
     first-order data (`weakHyps`) and applies its continuation once,
     outside the fold whose base is boxed; `splitStuck` takes two provers,
     so that the contraction of a recursion is at the iteration's binder.
     The search accepts them with a decoration per use.
   * Complete: `infers` in `bootstrap/free-topos/infer.geb` and `typers`
     and `normalizers` in `bootstrap/free-topos/combinator.geb`. Their
     depth of recursion is a constant at every use, eight levels and 64
     levels, and each is a fixed composition of its step (`inferStep`,
     `typerStep`, `normP`, doubled), each use of the step with a decoration
     of its own, so that a level's use of the level below under a fold
     raises the number of `!` from one level to the next. Each level adds
     a box, so that the depth of boxes of these definitions grows with
     their constants. The agreements relate a step at one fuel to the step
     of the next (`inferStep_rel`, `typerStep_rel`, `normP_rel`).
   * Complete: the normalization `normalize` in
     `bootstrap/free-topos/prove.geb`, in the same form (`normB`,
     `normStepB`, `NSt`): a level runs two rounds (`nsRound`), of a node's
     children and of the term its root rewrites to. The search accepts it
     with a decoration per use, and the agreement proceeds as the
     reduction's does (`normB_eq`, `normStep_eq`).
   * Complete: the conversion checker's environment machine,
     `machineReduce` in `bootstrap/free-topos/machine.geb`, in the same
     form (`machB`, `machStepB`). A job is one of the machine's three
     operations at its arguments, the evaluation of a term in an
     environment, the weak head normal form of a value and the normal
     form of a value's term in a context, and a job's state is
     first-order data: the jobs it waits for, and what it does with their
     results. A level runs six rounds (`msRound`), the most that the
     normal form of a fold needs. The search accepts it with a decoration
     per use. The agreement
     (`GebTests/Prototypes/FreeTopos/Agreement/Machine.lean`) is in the
     reduction's two parts: a level is the image of a function of its
     jobs (`machB_eq`), and that function's rounds are the steps of the
     machine's operations at the operations of the depth below
     (`eStart_reach`, `wStart_reach`, `nStart_reach`).
   * Deferred until after the bootstrap: `convCheck` in
     `bootstrap/free-topos/conversion.geb`, which
     the search rejects with a decoration per use. Its step at the
     application of a theorem (`stepApply`) finds the theorem's instance
     by matching the formula it is given, and so applies the base
     checker's step to the premises' results inside the function of the
     formula, reading the list of the premises' functions under a
     closure. The search accepts the other definitions of the conversion
     checker's layer, and accepts `convCheck` where that step reads no
     premise's result; a step that reads them outside the function of
     the formula is to be written, and the agreement
     (`GebTests/Prototypes/FreeTopos/Agreement/Conversion.lean`) proved
     of it.
   * Deferred until after the bootstrap: the compilers'
     sources, `resolve` in `bootstrap/reader.geb`, `typeIn` in
     `bootstrap/check.geb`, `rename` and `elabAt` in
     `bootstrap/modules.geb`, `expandExpr` in `bootstrap/datatype.geb`
     and in `bootstrap/stage1/datatype.geb`, and `synIn` in
     `bootstrap/stage1/typing.geb`. A rewriting of them changes the
     stage-1 compiler, of which the datatype language's completion
     ({ref "datatype-completion"}[The datatype language's completion])
     proves the soundness of the typing. The metalogic's program includes
     `reader.geb`, `check.geb` and `bootstrap/datatype.geb`, so that it is
     typable only after `resolve`, `typeIn` and `expandExpr` are rewritten.

   After each rewriting `scripts/bootstrap.sh` checks the fixed points,
   and the search is run again on the three programs.
3. Complete. The checker written in Geb, `bootstrap/affine.geb`, the last
   layer of the metalogic's program, proved in Lean to agree with
   {name}`Geb.Affine.check` by the method of the metalogic's checker
   (`GebTests/Prototypes/FreeTopos/Agreement/Affine.lean`); its own
   program is written typable.
4. Deferred until after the bootstrap, where it waits on the second
   step. The check in the build of every program's
   committed decoration, the checker's own among them.
5. Complete. A search written in Geb, `bootstrap/affine-search.geb`, run
   by `scripts/eal/search.sh`, which full self-hosting requires so that no
   external solver regenerates a decoration. An inference in polynomial
   time given a simple type derivation {citep BaillotTerui2005}[], for a
   system without sharing or polymorphism, is the search's starting point.
   That inference solves its linear constraints over the rationals and
   scales a solution to the integers, its constraints being homogeneous
   but for those of contraction, each a lower bound; the kernel's
   constants exclude the scaling, the step of an iteration having exactly
   one `!`. The search replaces it. The absolute level of a node of a type
   is the depth in boxes of the term the type is seen at with the numbers
   of `!` from the type's root to the node. A type moved across boxes
   changes that depth and the number of `!` at its root oppositely, which
   leaves every absolute level unchanged, and over depths and absolute
   levels every constraint of the discipline, the kernel's constants
   included, has the form `x ≥ y + c`. Such a system is satisfiable over the
   integers if and only if its graph has no cycle of positive weight, and
   its longest paths are its least solution. The constraints describing a
   definition's decorations, projected onto the levels of its type, are
   the longest paths between those levels, of the same form, where the
   search with z3 eliminates quantifiers. That the constraints have this
   form is not proved in Lean: the search writes its certificate after its
   verdicts and checks it by `bootstrap/affine.geb`, which decides whether
   a certificate is sound, and its verdicts are compared with those of the
   search with z3, on the examples by `scripts/tests/test-eal.sh` and,
   measured on the stage-0 and stage-1 compilers, with no definition's
   verdict differing. On the metalogic's program the search with z3 does
   not finish within ten hours, and `scripts/eal/compare.py DEFS OUT`
   compares parts, in which no verdict differs: its check of each
   definition alone rejects the definitions the search rejects; its check
   per use, on the definitions the certificate does not cover and those
   they use, every other definition exempted, accepts them; and of the
   remaining definitions the comparison is the certificate, which
   `bootstrap/affine.geb` accepts. The search rejects no definition of its
   own, which is written typable.

The programs are measured from their images. The stage-0 compiler's is
built by `geb-kernel build` from `bootstrap/stage0.manifest`; the stage-1
compiler's is the committed `bootstrap/compiler.img`; and the metalogic's
program's is the stage-1 compiler's image of the text of
`bootstrap/metalogic.manifest`, which `geb-kernel join` writes, made by
`geb-kernel run bootstrap/compiler.img main` with that text and the
image's path as arguments. `lake exe geb-defs IMAGE DEFS` writes an
image's definitions, and `scripts/eal/eal.py DEFS` and
`scripts/eal/search.sh DEFS OUT` check them alone and with a decoration per
use, naming each definition they reject.

A stricter requirement is a later step: elementary affine logic
without the exemption, to which the published soundness of the
oracle-free algorithm applies as proved. The fold whose step sees the
node cannot be defined in it, since its step receives the node whose
children its recursion also consumes, so that step replaces that fold
by a fold whose step receives the node under a box, or proves the
native copying of data sound. The search without the exemption,
`scripts/eal/eal.py --pure`, finishes on the stage-0 and stage-1
compilers and does not finish on the metalogic's program within fifteen
hours, so that this step also requires a search that finishes on it.

## Definitions and images
%%%
tag := "definitions-and-images"
%%%

:::table +header
*
  * Step
  * State
*
  * The closed bundle
  * Complete
*
  * The annotation table
  * Complete for kernel declarations: definition and binder names,
    comments and source occurrences are retained beside the bundle.
    Correspondence through module and datatype elaboration remains
*
  * The image and the host driver
  * Complete
*
  * The hash binding
  * Complete, in {ref "content-identity"}[Content identity]
*
  * Acceptance
  * Met
:::

* Lean: the closed bundle, a well-founded block of kernel definitions
  stored as a rose tree and linked through the reference node,
  evaluated by one fold over its order. {name}`Geb.Kernel.bundle`
  stores a program's definitions beside the table of their names, and
  {name}`Geb.Kernel.runEntry` loads a bundle by
  {name}`Geb.Kernel.load` and applies its named definition; a
  reference to a definition that is not earlier fails to load, so a
  loaded bundle is well founded.
* Lean: the annotation table of names and comments, keyed by vertex.
  Names of definitions are kept in the bundle. A separate pass over
  kernel declarations keeps their source document and maps source
  occurrences to kernel vertices
  (`Geb/Prototypes/Kernel/SourceAnnotation.lean`). Binder spellings address
  the successive lambdas of an abstraction and the lambda introduced by
  `let`; their source occurrences retain comments even for unused binders.
  Comments inside quoted data and type expressions without a corresponding
  core vertex remain in the document and are reported as unattached;
  trailing prose remains the document's trailing comments. Re-keying the
  table by definition CID keeps the source occurrences and their order,
  equal definitions retaining separate annotations, with valid addresses
  proved by {name}`Geb.Kernel.SourceAnnotation.valid_rekeyed`.
  `geb-kernel annotations SOURCE OUTPUT` writes a canonical record of
  the source, named core and correspondence after the kernel checks its
  definitions. `geb-kernel check-annotations RECORD` reads the retained
  source, recomputes its core and correspondence, rejects a stale header,
  and checks the definitions again. The record's retraction is
  {name}`Geb.Kernel.SourceAnnotation.read_write`. Neither command changes
  the image format or compiler inputs. The pass reads `def`, `deftype`
  and `defnum`; module and datatype elaboration need their own maps of
  source occurrences before those forms can use this correspondence.
* Lean: the image, a header of a magic number, a format version, a
  kernel profile and a bit count, followed by the word-level form of the
  interleaved wire format without sharing ({name}`Geb.Kernel.writeImage`).
  Its reader {name}`Geb.Kernel.readImage` rejects a wrong magic number,
  unsupported format or kernel profile, truncation, trailing data and non-zero bits
  beyond the count. Format `2` carries profile `1`, identifying
  `geb-kernel/v1`, separately from its format version. Format `1`
  implies that same profile. `geb-kernel migrate-image INPUT OUTPUT`
  validates either format and writes format `2`, retaining the bit
  count and payload bytes; {name}`Geb.Kernel.readImage_migrateImage`
  proves that migration preserves the decoded tree. The host driver,
  the executable `geb-kernel` over
  {name}`Geb.Kernel.Command.run`, builds an image from a program's
  source and runs an image's named definition on a file, presented as
  the tree whose children are the leaves of its bytes. The word-level
  codec agrees with the list form by test, not by proof.
* Lean: the host binding of the selected hash, if the
  content-addressed workflow is wanted before the library grows, with
  the node-digest rule restated for rose trees; digests are then a
  function of the image's canonical bytes.

Acceptance: an image holding a definition and a client of it
round-trips through the codec and runs a named entry point, and each
malformed variant is rejected. The image examples of
`GebTests/Prototypes/Kernel.lean` meet it. Through the host driver, on
one machine, reversing the bytes of a file of one mebibyte takes
0.58 seconds and summing them 0.19 seconds, at a peak of about 480
megabytes of memory: the plain representation costs hundreds of bytes
per node, which the optimized representation of the value-representation
chapter addresses later.

## Geb grows in itself
%%%
tag := "geb-grows-in-itself"
%%%

:::table +header
*
  * Step
  * State
*
  * The libraries and serializer, the reader, the type checker, the
    elaborator, and its self-compilation
  * Complete, with the datatype language's completion
*
  * Acceptance
  * Met
:::

* Geb: libraries of lists, bytes and text, label operations and tree
  utilities, written in kernel S-expressions; the serializer first,
  which must match the seed codec byte for byte, then the reference
  resolver. The sources are under `bootstrap/`: `prelude.geb` names
  the kernel's labels and primitives by numeral abbreviations and holds
  list and digit utilities, and `serialize.geb` writes a tree's image,
  which `GebTests/Prototypes/Stage0.lean` compares with
  {name}`Geb.Kernel.writeImage` byte for byte, on labels of zero and
  beyond a machine word, a node of many children, and the bundle of
  the serializer's own program. These are measured on the growing bundle of the compiler's
  own source before interning, cached hashes, succinct pages or
  parallel evaluation are added.
* Geb: the reader, from bytes to trees with name resolution, accepting
  exactly the syntax the seed reader accepts, abbreviations included.
  The Lean reader remains as the independent route.
* Geb: the kernel type checker, compared with the Lean one on valid
  and malformed fixtures.
* Geb: a minimal elaborator in kernel S-expressions: named variables,
  definitions, and signature declarations whose constructors,
  recognizers and folds are derived generically. `bootstrap/datatype.geb`
  expands the forms of the datatype language into kernel S-expressions
  before the
  reader resolves them: a datatype declaration, whose values are erased
  to trees, the node labelled by a constructor's position over its
  fields, a last field taking the remaining children; case analysis,
  exhaustive unless it has an else clause, a clause's fields bound in
  order by walking the list of the children, each to the head of those
  remaining, so that no field is reached by a numeral of its position;
  structural recursion at a result type, the kernel's fold whose step
  sees the node, at a suspended result, the clause's fields taking the
  children's suspended results in order, walked alongside the children,
  so that no clause is evaluated at the subtrees of fields that are not
  recursive and no subtree is rebuilt; and functions with result
  types. A program of
  kernel forms alone expands to itself, so the fixed point holds with
  the expansion in the compiler. Recognizers, type parameters and a
  static check of datatypes are the datatype language's completion
  ({ref "datatype-completion"}[The datatype language's completion]). Module
  elaboration renames source binders into a private namespace before
  expansion, so their spelling cannot capture a generated primitive or
  recognizer reference. A pattern repeats `&` at its constructor's
  remaining-children field. `_` ignores a field, including the forcing of a
  recursive result; named fields retain their bindings even when unused.
  Subsequent fields still receive the children at their declared positions.
* Geb: the elaborator rewritten in the datatype language it accepts,
  and its staged self-compilation.

Acceptance: the fixed point of the section on what self-compilation
establishes, on images, becomes a continuous-integration target, and
the committed image is a build artifact.

The fixed point holds for the stage-0 compiler written in the kernel's
syntax. `bootstrap/reader.geb` reads text into a program's bundle as the
seed's reader does; `bootstrap/check.geb` is the kernel's type checker,
deciding as the typing half of {name}`Geb.Kernel.infer` decides; and
`bootstrap/compile.geb` composes them with the serializer, from a
program's source to its image, or to the empty file when the program
does not read or is ill-typed. Built by the seed and run by the Lean
evaluator on its own source of about twenty-five kilobytes, it checks
its own definitions' types and produces the seed's image of itself byte
for byte in 0.22 seconds on one machine, and the image it produces
reproduces itself. The examples of `GebTests/Prototypes/Stage0.lean`
compare the checker with the seed's on the kernel's examples, the
compiler and malformed terms, and the compiler with the seed on the
kernel's examples, rejected and ill-typed ones included, and on its own
source, on every build.

The stage-1 compiler is the stage-0 compiler with the expansion of the
datatype language rewritten in the datatype language,
`bootstrap/stage1/datatype.geb`:
datatypes for optional trees, S-expressions and declarations, case
analysis and structural recursion in place of tests of labels and folds,
and functions with result types, computing the same function of a
program's forms but that it writes each abstraction over several
binders as abstractions over one, which the reader resolves to the same
term. The seed cannot read the datatype language, so the
stage-0 compiler
builds its image; run from that image, the stage-1 compiler compiles its
own source to the same image, of about sixteen kilobytes, in 0.61
seconds on one machine, and the image it produces reproduces itself.
`GebTests/Prototypes/Stage1.lean` checks this fixed point and the
agreement of the two compilers on the programs in the datatype language
and the
kernel's examples on every build. The rewrite needed neither generated
recognizers nor type parameters, which the datatype language's
completion adds before substantial authoring. The stage-0 sources remain
the independent route from the seed.

### The datatype language's completion
%%%
tag := "datatype-completion"
%%%

State: complete, under the conditions that the transfer of the typing's
soundness to Lean keeps as hypotheses, whose proofs follow the bootstrap
(the road map).

A source whose types are trees annotates every value of a declared
datatype as `T`, taking an equation's sides as `(eqn T T)` and optional
trees as `(m T)`, and an expansion that ignores the types of fields
accepts it. Which datatype a value is meant to belong to is then recorded
nowhere, and it is information no tool recovers later. The layers of the decisions make the datatype
language's types denote recognized types instead, a datatype being the
subset of trees its recognizer accepts, a subobject
`{t : T | rec_D t}` of the tree object in the metalogic, whose language
is typed throughout. The completion consists of six parts, all of which
precede substantial authoring:

:::table +header
*
  * Part
  * Content
*
  * Datatype names as types
  * `(m Opt)` rather than `(m T)`, in fields, parameters and results
*
  * Static check at every use
  * Constructors produce `D`, case analysis and structural recursion
    consume `D`, and fields and results are checked; `D` and `T` are
    distinct types, with no implicit conversion between them
*
  * Representation and decoding
  * `D`'s representation `D → T` and its decoding `T → 1 + D`, each
    written explicitly where it is used
*
  * Generated recognizers
  * The kernel program deciding membership in `D`, which decoding and the
    meaning of `D` need
*
  * Type parameters checked opaquely
  * A parameter `X` has no representation; it is instantiated at
    elaboration, as the decision on layers states, with the interface's
    operations passed as values
*
  * Soundness of the typing
  * A checked program maps members of `D` to members of `E`, so that
    typed programs translate into morphisms between subobjects; proved
    with the metalogic's prover in Geb
:::

The types are exactly those of the mathematics. A datatype `D` is the
initial algebra of the polynomial functor its declaration presents: its
constructors are the algebra's structure map, its case analysis the
inverse that Lambek's lemma gives, and its structural recursion the fold.
The encoding of a constructor as the node of its position over its
fields' encodings makes the trees an algebra of the same functor, so
initiality determines the representation `D → T` as the unique algebra
morphism, chosen by no convention; it is a monomorphism, and `D`'s
recognizer cuts out its image. The recognizer decides membership, so the
image is a complemented subobject and decoding `T → 1 + D` is a total
morphism. `D` and `T` are distinct types: a tree operation such as
`label` or `child` applies to a value of `D` only through its
representation, written where it is used, which marks exactly the code
that depends on the encoding. The kernel erases the distinction, the
representation compiling to the identity on trees, and the soundness of
the typing relates the two.

The first five parts are work of the elaborator, a Geb program; the
kernel is unchanged, and the check is outside the trusted base, since a
wrong check can accept an ill-typed program but cannot change a kernel
term's meaning. Every source of the datatype language is retyped
exactly, the metalogic's checker in Geb included; the stage-0 sources,
written in the kernel's syntax, keep the kernel's types, exact for a
kernel whose only type of data is the trees. The soundness theorem lets
a proof use a datatype's type as a hypothesis; it is proved by induction
on the check.

The typing is written in the datatype language
(`bootstrap/stage1/typing.geb`) and runs in the stage-1 compiler alone. The
stage-1 expansion first writes a program's forms with their datatypes,
marking by nodes that no reader writes the declarations of datatypes, the
coercions it knows to hold at a datatype's constructors, its node at the
datatype and each argument at its tree, and each case analysis and
structural recursion, over its datatype, its scrutinee, each clause's
constructor's label and variables, and the clauses' bodies. The typing
checks the clauses against the datatype's marker: each clause's label is
that of exactly one of the marker's constructors, whose fields its
variables bind, each at the type the marker gives the field, and every
constructor's label is a clause's unless an else clause ends them; the
erasure writes the chain of tests of the scrutinee's label. The
typing synthesizes each definition's type from its term, resolving names
as the reader does, and names the first definition it rejects
(`Datatype.typeErrorOf`). It checks a program's markers before its other
forms, each in its order, so that every form is checked with the markers of
all the program's datatypes, of which it reads those of the datatypes
declared before it; the erasure keeps the forms' order. A keyword names no
term: an atom naming one of
the typing's keywords has no type, though a binder may take its name, and a
list headed by such an atom has a type only in one of that keyword's forms,
since the reader writes it as the keyword's node or as an application, by
its arity. A function applies only at an arrow type of exactly a domain and
a codomain: at a node of the arrow's label with fewer children, the logical
relation holds of every value. The erasure of the checked forms is the program the stage-0
expansion writes, which erases the same forms without checking them, but
for each abstraction over several binders, which the stage-1 expansion
writes as abstractions over one binder each, and for each representation,
which the stage-1 erasure writes as the list of its term alone, the term's
application to no arguments, so that the erasure of a list is a list; the
reader resolves each to the same term, so the two compilers agree on every
program the typing accepts and the fixed points hold. The keyword `data`
declares a datatype distinct from the trees and from every other
datatype. Three forms cross between a datatype
and the trees:

:::table +header
*
  * Form
  * Meaning
*
  * `(rep e)`
  * the representation of a value `e` of a datatype: its tree
*
  * `(decode D e f c)`
  * `f` applied to the tree `e` when `e` is a member of `D`, and `c`
    otherwise: the universal property of the coproduct `1 + D`, used
    directly, so that no type of optional values is needed
*
  * `(datum D d)`
  * the quoted tree `d`, checked at elaboration to be a member of `D`
    and to name no numeral abbreviation, which the reader would replace
:::

Module elaboration renames source binders with the private prefix `%%`
before the typing receives them. The core typing admits no binder named
`rep`, `decode` or `datum`: the erasure leaves every binder the typing
accepts as the typing reads it. Nor does it admit
a binder taking a name that the expansion and the erasure write free under
the program's binders: a primitive, the unit value, and the recognizer
`D.member` of a datatype `D`. The names the erasure binds around the terms
it is given, the variable `%e` of a decoded tree and those of a case
analysis's and a structural recursion's scrutinee, node and suspended
results, the typing reads them in, so that a decoding's function and
default, and each clause's body, are typed in the scope the erasure gives
them. Clause variables may use `%%`, but not the erasure's single-`%`
prefix, among whose names it binds a clause's. Each name the expansion and the
erasure write thus refers to what they write it for. Conversely, the names
beginning with `%` are the implementation's: module elaboration, the
expansion and the erasure bind and write them
around a program's code, so the seed and both compilers reject a program whose source
has an atom beginning with `%` outside its quotations and datums, and each
name a program writes refers to what the program declares.

Decoding is decided by the recognizer `D.member`, which the stage-0
compiler writes where a program refers to it (`bootstrap/recognize.geb`),
from a marker the expansion leaves after the constructors of each
datatype `data` declares: one fold of the tree whose result at a node
is the node over the bits of its membership in `D` and in each datatype
on which `D` depends. The expansion writes the type a decoding or a datum reads with
its abbreviations expanded, and the typing admits only a datatype's own
name there, so that a type abbreviation means the datatype it abbreviates
in these forms as in every other, and the recognizer the erasure names,
and the marker the datum is checked by, are the datatype's own. It also
requires that the reader read the recognizer's name as written in the
scope of the variable `%e` the erasure binds around it: a name neither
reserved, nor the implementation's, beginning with `%`, nor a numeral, nor
abbreviated, so that a decoding's
erasure applies the recognizer whatever numeral abbreviations the program
declares. The erasure of a case analysis and of a structural recursion
writes numerals, the labels it tests and the default of the head of an
empty list of children, so the typing rejects a numeral abbreviation
named by a numeral, `(defnum 0 1)`, which the reader would expand in
them.

A template, a module with parameters, is checked once at opaque
arguments, as well as at each import that instantiates it: module
elaboration, in Geb and in Lean, writes at its declaration the form
`(%generic …)`, its instance at a fresh sort `(%sort S)` for each sort
parameter and a fresh constant `(%postulate P A)` of the parameter's type
for each operation. The stage-1 compiler checks it after the
declarations before it, a sort being distinct from every other type and
without representation, and every compiler then drops it, so a template
whose code inspects the trees of its sort is rejected though no import
instantiates it. A declaration with type parameters of its own is
checked in such a form where it is declared
({ref "polymorphic-definitions"}[Polymorphic definitions]). Complete: the
typing, the three forms, the recognizers, the opaque check of templates,
and the stage-1 compiler's own sources retyped, its typing, expansion and
Lean backend declaring their forms,
types, documents and terms by `data` with the representations they had,
and its lists and optional values using `Seq` and `Option` of `bootstrap/seq.geb`.
The metalogic likewise declares its records by `data`. Its combinator prover uses
`Combinator.Comp` at the result types of computations and composes them with one
generic `bind`. Equations relate the emitted instances at equal erased types to
their common Lean functions. Complete: the
soundness of the typing, stated in the internal language of the stage-1
compiler composed with the reader and the evaluator written in Geb, by a
relation extending the fundamental lemma's at the datatypes, and proved
at atoms (`GebTests/Prototypes/FreeTopos/DatatypeBase.lean`, its
certificates checked by `GebTests/Prototypes/FreeTopos/Certified/Datatype.lean`)
and at the keywords' forms one keyword at a time, given the soundness at
their elements (`GebTests/Prototypes/FreeTopos/DatatypeList.lean`, its
certificate checked by
`GebTests/Prototypes/FreeTopos/Certified/DatatypeList.lean`), and
at an abstraction over several binders from that at an abstraction over
one, by induction on the list of its binders
(`GebTests/Prototypes/FreeTopos/DatatypeLam.lean`); at the
representation of a member as a tree, from that at the application of
its term to no arguments, a member's quotation being a tree's
(`GebTests/Prototypes/FreeTopos/DatatypeData.lean`); at the application
of a head to any number of arguments, by induction on the arguments,
given that no keyword names the head as each stage reads it
(`GebTests/Prototypes/FreeTopos/DatatypeApply.lean`); at a list headed
by the keyword of one of the kernel's constants but the primitives, as
the application of the constant to the further elements, related at
the typing's type of it by the normalization proof's lemmas at the
relation extending the fundamental lemma's, the type the constant
carries quantified apart from the type it is related at
(`GebTests/Prototypes/FreeTopos/DatatypeFolds.lean`); at every list,
given the soundness at its elements: a list headed by a keyword at that
keyword's forms, any other number of elements refuted by the typing, and
a list headed by an atom no keyword names, by a list or by a node of
another label at applications, the expansion of a list being a list
(`GebTests/Prototypes/FreeTopos/DatatypeAssembly.lean`,
`GebTests/Prototypes/FreeTopos/DatatypeLists.lean`); and at every
tree, by induction on rose trees
(`GebTests/Prototypes/FreeTopos/DatatypeSound.lean`), given the
soundness at the lists headed by `datum`, `decode`, `case` and `cata`,
which it then discharges
(`GebTests/Prototypes/FreeTopos/DatatypeClosed.lean`).
A datum's quotation is related at the datatype the form names
(`GebTests/Prototypes/FreeTopos/DatatypeDatum.lean`), and the
conditional a decoding's erasure writes on the datatype's recognizer
converges to a value related at the result type
(`GebTests/Prototypes/FreeTopos/DatatypeDecode.lean`). A case analysis's
erasure binds the scrutinee, tests its label against the clauses'
constructors, and walks its children along a clause's fields
(`GebTests/Prototypes/FreeTopos/DatatypeCase.lean`,
`GebTests/Prototypes/FreeTopos/DatatypeClauses.lean`,
`GebTests/Prototypes/FreeTopos/DatatypeCaseSound.lean`); a structural
recursion's folds into suspended results, related at the members of the
datatype alone, the step only suspending, so that the fold converges at
every tree
(`GebTests/Prototypes/FreeTopos/DatatypeCata.lean`,
`GebTests/Prototypes/FreeTopos/DatatypeCataClauses.lean`,
`GebTests/Prototypes/FreeTopos/DatatypeCataChain.lean`,
`GebTests/Prototypes/FreeTopos/DatatypeCataSound.lean`,
`GebTests/Prototypes/FreeTopos/DatatypeCataCore.lean`,
`GebTests/Prototypes/FreeTopos/DatatypeCataSrc.lean`).
The statement assumes of the definitions and the named context what the
compilers ensure of a whole program: the relation's markers are the
typing environment's, those of all the program's datatypes; the recognizer
of each datatype, where the program
refers to it, decides membership in it; no definition takes a
primitive's name or the unit value's; and each name the context gives a
type is one the typing admits as a binder's. The relation holds at an
opaque sort as at the trees, its erasure, of which a field of a template's
datatype holds any. No predicate variable stands for a sort in it, so
the soundness states of a template's code what holds at the trees, and
nothing uniform in the sort; a statement uniform in a type parameter is
obtained after the bootstrap, where type parameters become parameters
over internal universes (below). The definitions the expansion
generates, which a source form's soundness does not reach, are proved
apart: a recognizer's
S-expressions denote a function deciding membership
(`GebTests/Prototypes/FreeTopos/DatatypeRecognizer.lean`), and a
constructor's definition denotes a value related at its type
(`GebTests/Prototypes/FreeTopos/DatatypeConstructor.lean`). The typing of
each field's coercion gives its relation, so that the proof reads neither
the positions of the fields nor the kernel's typing. At a whole program
the assumptions are discharged by induction on the program's forms, at
all states of the expansion, the typing and the reader run in step: the
definitions the reader has are related to the typing environment's, the
recognizers among them deciding membership, and each form's steps leave
states of which that holds again
(`GebTests/Prototypes/FreeTopos/DatatypeProgram.lean`,
`GebTests/Prototypes/FreeTopos/DatatypeProgramRuns.lean`,
`GebTests/Prototypes/FreeTopos/DatatypeProgramStep.lean`). A form at
which the expansion does not fail is a definition, a type or a numeral
abbreviation, a function, a template's instance or a datatype's
declaration. A declaration's forms are read in the order the expansion
writes them: the datatype's node; each constructor's definition, sound
at the states it is read in by the soundness of the definitions the
expansion generates, whose hypotheses the states' invariant gives
(`GebTests/Prototypes/FreeTopos/DatatypeProgramCtor.lean`); and the
marker, at which the datatype's recognizer is written where the program
refers to it and decides membership
(`GebTests/Prototypes/FreeTopos/DatatypeProgramData.lean`). The result
assumes of a program that each body the expansion writes for a
definition is a source form at the numeral abbreviations before it,
which a run over the program's forms tests; that no name a form
declares, a constructor's
and a recognizer's among them, is one of the implementation's; that
each marker is the one its datatype's atom finds among the markers,
names its datatype by an atom other than the trees' type and the unit
type, and has at most one constructor of each label; and that the
digits of a label read as the label and are fixed by the expansion of
numeral abbreviations. The paragraphs below describe the transfer of
the result to Lean and what becomes of those assumptions. The
developments of the soundness
continue from one another in no one order, each citing the statements
of those it continues from, so the modules of
`GebTests/Prototypes/FreeTopos/Certified/` check each after those
statements and compose them by validity
({name}`Geb.FreeTopos.Internal.valid_of_checkAfter`):
`GebTests/Prototypes/FreeTopos/Certified/DatatypeClosed.lean` states that
the soundness at every tree is valid in every model of the program, and
`GebTests/Prototypes/FreeTopos/Certified/DatatypeProgramSound.lean` that
the soundness of a whole program is, the certificates one search writes
being checked one after another by one evaluation
(`GebTests/Prototypes/FreeTopos/Certified/Chain.lean`). The program's
constants are ones the check accepts, each definition compiling over
those before it
(`GebTests/Prototypes/FreeTopos/Certified/DatatypeAccepted.lean`), so
the theory of a topos extended by their definitions has models; and the
soundness of a whole program, stated as one formula without hypotheses,
is true, with every definition unfolded, in every model of the theory
of a topos itself
(`GebTests/Prototypes/FreeTopos/Certified/DatatypeProgramTheory.lean`),
the topos of types and functional relations among them, in which the
transfer to Lean reads it. There the hypotheses and the conclusion of
the soundness read as predicates of the lists of forms, each the truth
of its formula's arrow, and the conclusion holds of every list of which
the hypotheses hold
(`GebTests/Prototypes/FreeTopos/Certified/DatatypeProgramReading.lean`).
The soundness's program extends the translation of the compilers'
kernel program, whose definitions represent the globals the kernel
loads from it
(`GebTests/Prototypes/FreeTopos/Certified/DatatypeTranslated.lean`), so
a formula built from references to the compilers' definitions
represents the proposition built the same way from the loaded globals'
values ({name}`Geb.FreeTopos.Translation.RepK`). The hypotheses that
the compiler's passes succeed are read so: the forms expand, their
typing rejects none, the recognizers can be written, the reader reads
the result and the kernel types its terms, each a statement that a tree
the loaded compilers compute has a label other than zero or equals
another
(`GebTests/Prototypes/FreeTopos/Certified/DatatypePasses.lean`). The
soundness then holds of a list of trees of bitstrings that represents a
kernel list of forms on which those passes succeed, where its remaining
hypotheses hold
(`GebTests/Prototypes/FreeTopos/Certified/DatatypeProgramPasses.lean`).
The conclusion is read the same way. The definitions it is stated by
represent functions and predicates of Lean built from the loaded
globals' values: convergence of a function of the fuel, the evaluator's
functions at a level of fuel
(`GebTests/Prototypes/FreeTopos/Certified/DatatypeStatements.lean`), and
the relation at a type of the datatype language, the fold of the type's
tree that the internal definition is, over Lean's trees
(`GebTests/Prototypes/FreeTopos/Certified/DatatypeRelation.lean`). The
conclusion's two formulas then represent statements of Lean about the
evaluator the kernel loads: each name the typing environment gives a
type has an index among the reader's names, at which the definitions
have a term whose evaluation converges to a value related at the type;
and each datatype's recognizer evaluates to a function whose
application to the quotation of a tree converges to the quotation of a
tree true exactly when the tree is a member of the datatype
(`GebTests/Prototypes/FreeTopos/Certified/DatatypeConclusion.lean`). The
soundness concludes that statement where the loaded compilers' passes
succeed on a kernel list of forms and its remaining hypotheses hold of
the list that represents it
(`GebTests/Prototypes/FreeTopos/Certified/DatatypeProgramConclusion.lean`).
The remaining hypotheses are read the same way, the runs over the
program's forms as Lean's left folds of the steps the loaded compilers
compute
(`GebTests/Prototypes/FreeTopos/Certified/DatatypeFolds.lean`,
`GebTests/Prototypes/FreeTopos/Certified/DatatypeHypotheses.lean`), and
every kernel list of trees is represented by a list of trees of
bitstrings. The soundness is then a statement of Lean about the
kernel's lists of forms alone
(`GebTests/Prototypes/FreeTopos/Certified/DatatypeProgramExplicit.lean`):
at a list of forms on which the loaded compilers' passes succeed, whose
definitions' bodies pass the test of source forms, whose markers and
forms are as the soundness assumes, and with the numerals' digits read
back and fixed, each definition the typing gives a type evaluates to a
value related at the type and each datatype's recognizer decides
membership. Of those hypotheses, the conditions on what the expansion
writes stay hypotheses of the transfer: the test of source forms and
the condition on each marker among the kernel forms are computed from a
program's forms, and the conditions on the markers' names and
constructors are stated of every name and of every label; their proof
of every program on which the passes succeed follows the bootstrap (the
road map). So do the conditions on the names a form declares, which
are computed from a program's forms: the expansion's passes do not
check them, and their proof is one about the module elaboration that
gives the expansion its forms.

The values the soundness reads are functions of Lean. The kernel loads
the program the soundness is stated in
(`bootstrap/datatype-soundness.manifest`) to the Lean the bootstrap
compiler emits from it
(`bootstrap/lean/GebMirror/DatatypeSoundness.lean`), each step of the
loading a theorem the kernel checks
(`GebTests/Prototypes/FreeTopos/Certified/DatatypeLoad.lean`), and the
program loaded has, definition by definition, the trees of the one the
soundness is stated in, as Lean's evaluator decides
(`GebTests/Prototypes/FreeTopos/Certified/DatatypeMirror.lean`). The
two facts about the numerals' digits, which depend on no program, hold
of the mirror
(`GebTests/Prototypes/FreeTopos/Certified/DatatypeNumerals.lean`): the
typing's digits of a label are its shortest decimal spelling, defined
as the metalogic's printer defines them, which the reader reads as the
label and whose characters, no atoms, the expansion of numeral
abbreviations fixes. The soundness is then a statement about the
mirror's functions with no parameter but a program's forms
(`GebTests/Prototypes/FreeTopos/Certified/DatatypeProgramMirror.lean`).

The passes succeed on the forms the compiler accepts. The expansion of
a program gives a result only where the forms expand and the rejection
their typing ends in is not labelled as a name, and the result is then
the erased forms; the rejection is then the absent name, the typing's
step giving a state the absent name or a name and leaving a state that
rejects as it is
(`GebTests/Prototypes/FreeTopos/Certified/DatatypeEntry.lean`). The
soundness is therefore of every list of forms at which the expansion of
the program, the insertion of the recognizers, the reader and the
kernel's typing each give a result, as `bootstrap/compile.geb` applies
them to the forms module elaboration gives, under the hypotheses the
transfer keeps
(`GebTests/Prototypes/FreeTopos/Certified/DatatypeProgramAccepted.lean`).
At the type of trees and at a datatype the relation of a value to the
type refers to no relation at another type: the value is a tree's
quotation, and at a datatype the tree is a member of it by the markers
of the typing environment
(`GebTests/Prototypes/FreeTopos/Certified/DatatypeMembers.lean`). Of a
definition of one of those types the soundness therefore states a fact
about the evaluator alone: the evaluation of the term the reader reads
for it converges to such a quotation
(`GebTests/Prototypes/FreeTopos/Certified/DatatypeProgramMembers.lean`).

The rewriting of the definitions the elementary-affine search rejects in
the compilers' sources follows the bootstrap; it changes the stage-1
compiler, of which this completion's soundness of the typing is proved
({ref "interaction-net-affine-certificates"}[Elementary-affine
certificates], the second step).

Abstraction is mathematical, not syntactic, and needs no mark of its
own. An interface is a theory, a presentation of operations and axioms
(`docs/definitions.md` § Definitions as presentations). Generic code is
a module over it ({ref "modules"}[Modules]), parameterized by an opaque
type and by the interface's operations, so it holds no reference to a
concrete type and has no representation to inspect. Instantiation is
interpretation by the universal property, evaluation into an
implementation, a model of the theory, as {name}`Geb.Definition.eval` and
{name}`Geb.Definition.derivedAlg` evaluate. In the metalogic this is the
topos generated by the language extended by the interface's constants
and axioms, from which an implementation determines a logical functor,
so a theorem proved of the generic code holds of every instance
{citep LambekScott1986}[]. A certificate is a hypothesis: code using a
proof of a proposition works under it, in the slice over the
proposition's subterminal, and instantiating supplies the proof. The
prover's contract, any checked certificate of the statement, is kept by
clients written so.

Type parameters are sorts through the bootstrap. After it, written in Geb
among the first items, they become parameters over internal universes
(the road map). A universe is a family `El → U`, `U` an object of codes
and `El X` the type the code `X` names. Two are defined from the
exponentials and power objects every topos has {citep MacLaneMoerdijk1992}[],
and interpret a code by membership. Every value is a tree and a datatype
is a complemented subobject of `T`, so the datatypes have codes in `2^T`,
the morphisms `T → 1 + 1`, a datatype's code being the transpose of its
recognizer, with `El X = {t : T | X t = 1}`; and the subobjects of `T`,
the setoid language's subset types of trees among them, have codes in
the power object `Ω^T`, with `El X = {t : T | t ∈ X}`. Internal
categories whose objects and arrows are carried by subobjects of `T`
form an object too, a subobject of a product of power objects, so a pair
of such a category and one of its objects is a parameter of an ordinary
type; using the elements of that object takes an interpretation of the
category in a universe. Code generic over an opaque sort converts to code
over a universe by the universal property above: sending the sort to the
generic family `El → U` is a model of the extended language in the slice
over `U`, which determines a logical functor, so every theorem about the
generic code holds of the converted code {citep LambekScott1986}[].

No universe interprets every object of the topos. The free topos with a
natural numbers object contains arithmetic, and its syntax, being
inductively generated, has codes in it. A family `El` over the codes of
its objects with `El ⌜A⌝ ≅ A` for every closed object `A` would, at the
codes of subterminals, make `Tr c := ∃ e : El c` satisfy `Tr ⌜φ⌝ ↔ φ` for
every closed proposition `φ`. The diagonal lemma gives a `ψ` with
`ψ ↔ ¬ Tr ⌜ψ⌝`, hence `ψ ↔ ¬ψ`, which is contradictory in intuitionistic
as in classical logic; the free topos being non-degenerate, no such
family exists, which is the undefinability of truth {citep Tarski1935}[].
The codes of the whole language are therefore data that a program
constructs and inspects but that no program interprets uniformly, and
each universe interprets a part of the topos. Within their parts `2^T`
and `Ω^T` meet no such limit, since their codes are not syntax: a code is
the subobject itself, an element of an exponential or a power object, and
no step interprets a program's text.

## Speed and a second host
%%%
tag := "speed-and-second-host"
%%%

:::table +header
*
  * Step
  * State
*
  * The second host
  * Deferred until after the bootstrap, where it waits on the
    comparison of machines
*
  * Accelerations
  * Complete: the binding, the shadow mode, and the accelerations of the
    conversion checker's reduction by the environment machine and of the
    hash written in Geb
*
  * The compilers
  * The Lean backend is complete; the interaction-net target is
    deferred until after the bootstrap, where it waits on the
    comparison of machines
*
  * Acceptance
  * Met
:::

* After the bootstrap, a systems-language host: the evaluator and
  loader ported from the Rust crate of the value-representation
  prototypes.
* Lean and Geb: accelerations bound to a definition by its name, each
  proved in Lean equal to the definition it is run in place of, with the
  shadow mode that runs both. A line of `bootstrap/accelerations` names
  a definition, the Lean function run in its place, the function that
  runs both and compares them, and the module declaring the two, and
  `scripts/accelerate.py`, which `scripts/bootstrap.sh` applies to each
  module of emitted Lean, binds the first to the definition
  (`implemented_by`): the definition keeps the value the compiler
  emits, which the loading of its program and the proofs about it read,
  and compiled code runs the function bound, which is given the
  definition's own code. The environment variable `GEB_ACCELERATION`
  selects, when the Lean is emitted, the function that runs both
  (`shadow`), which reports a difference on the standard error and
  takes the definition's value, or no binding (`none`). The Lean
  compiler does not check a binding; the proof that the function bound
  is the definition is a theorem beside the definition's agreement. The
  conversion checker's reduction by the environment machine is the first,
  the machine in Lean in place of the machine written in Geb
  ({ref "conversion-continuation"}[Completing the checker with a step of
  conversion]). The hash written in Geb is the second, the host binding
  {name}`Geb.Blake3.hash` in its place at the leaves of a list of bytes
  and the hash written in Geb elsewhere
  ({name}`Geb.Blake3.Accelerate.hashRun`). The hash is a module of its
  own, `bootstrap/blake3.geb`, whose program `bootstrap/blake3.manifest`
  the compiler emits as `GebMirror.Blake3`, and `Identity` imports it
  ({ref "content-identity"}[Content identity]). The emitted hash is proved
  in Lean equal to the host binding at every list of bytes
  (`blake3_agrees` of `GebTests/Prototypes/Kernel/Blake3Mirror.lean`):
  the exclusive or, the rotations and the addition modulo `2^32` written
  by arithmetic are the operations on words of 32 bits at their values,
  a word of the state of the compression function being related to a word
  of 32 bits where it is congruent to it modulo `2^32`, since the high
  word of the counter is written without that reduction; the iterations
  written in Geb are the folds over ranges and over the numbered prefixes
  of lists that the host binding writes; and a list's pieces, written by
  a right fold that numbers its elements from the end, are those the host
  binding takes by position. In one run of
  `GebBench/Prototypes/Kernel/Blake3Mirror.lean`, on a machine running
  other processes, the hash written in Geb took 8.1 and 27.5 seconds at
  inputs of 64 and 256 kibibytes, where the bound hash took 0.14 and
  0.54 and the host binding 0.07 and 0.57; at a mebibyte the bound hash
  took 4.2 seconds.
* Geb: a compiler emitting Lean; the
  optimized compiler compiles itself. The emitted Lean is
  committed beside the image, each definition under a name derived
  from its Geb name and in the order of the source, so that a change
  of the compiler's source changes the emitted definitions it touches
  and no others. After the bootstrap, compilers to the other targets
  that the comparison of machines selects, the staged interaction
  system for an interaction-net runtime among them.

Acceptance: the compiler emitting Lean reaches the fixed point on
emitted Lean, which regenerates the committed Lean byte for byte. The
second host's acceptance, after the bootstrap, is that both hosts reach
the same image fixed point.

What the sections before the choice of machine fix for this one: a
second host implements
the kernel as {name}`Geb.Kernel.infer` defines it, the labels of its
types and terms and the table {name}`Geb.Kernel.prims`, whose indices
are only extended, together with the image format of
{name}`Geb.Kernel.readImage`; its acceptance is the stage-0 and stage-1
fixed points reproduced on it. A compiler emitting Lean follows the
denotation's structure: a kernel type becomes the Lean type
{name}`Geb.Kernel.Ty.den` gives it, the fold becomes
{name}`Geb.RoseTree.elim`, and each primitive its Lean definition, so
that the emitted program is the denotation written out, and the
executable fixed point of the section on what self-compilation
establishes takes Lake's build as the host build.

The Lean backend is constructed. `bootstrap/stage1/lean.geb`
writes a checked program's bundle as a Lean module in which each
definition, in order and under its name, is its denotation written with
the functions of the namespace `Geb.Kernel.Const`, those the seed's
denotations apply at the denotations of their types; the constants are
referred to by qualified names, which no definition's name can capture.
A variable is named by its binding depth, a binder whose variable is
unused is written `_`, an abstraction applied to a value is written as
a `let`, and the text is laid out in groups, each printed on one line
when it and the text following it up to the next line break fit within
100 columns and within 70 columns beyond the indentation. The stage-1
compiler with this backend, built by the stage-0 compiler, is committed
as `bootstrap/compiler.img`, and the Lean it emits from its own source
as `bootstrap/lean/GebBoot.lean`, which Lake builds into the executable
`geb-compile`. That executable compiles the compiler's source to the
committed Lean and the committed image byte for byte, which is
`B(S) = C1(S)` of the section on what self-compilation establishes.
`scripts/bootstrap.sh regen` regenerates both artifacts, and
`scripts/bootstrap.sh check`, run by continuous integration and the
pre-push checklist, checks every fixed point with the compiled
executables. In one run on one machine the compiled compiler emits its
Lean in 4.1 seconds, where its image run by the Lean evaluator takes 12.9
({ref "improvements"}[Improvements]).

`scripts/bench-bootstrap.sh` times both compilers on the compiler's own
source and the prover of Gödel's T on the files of theorems its tests
check, and compares two builds. Byte-identical copies of an executable
were measured to differ in speed by up to a quarter, reproducibly per
copy, a bias of the kind an executable's layout causes
{citep MytkowiczDiwanHauswirthSweeney2009}[]; a comparison timing one
copy per build can therefore report a difference that is only layout.
The script times each build over several copies of its executables,
written independently and rotated across rounds that alternate the
builds' order, and reports each copy's medians beside the whole ones.
Measured so, the fold whose step sees the node made the compiler run
by the Lean evaluator 5 percent faster, the compiled compiler 3 percent
faster and the prover 13 percent faster on the datatype language's
theorems, and made the prover 4.5 percent slower on the theorems about
the type checker, whose source it extends with the new fold's case; on
the same input files the two provers do not differ measurably, nor do
they on the other workloads. Moving the new fold's tests to the ends of
the type checker's and the prover's chains of tests made no measurable
difference.

## Content identity
%%%
tag := "content-identity"
%%%

:::table +header
*
  * Step
  * State
*
  * The identity-bearing payload and the format of identifiers
  * Complete: definitions in Lean and Geb; frozen when durable
    identifiers are published, deferred until then
*
  * The node-digest rule, the hash, the migration
  * Complete: the hash, the migration, the linker, the re-keying of
    names and the identifiers of modules in Lean and Geb, agreeing, the
    linker's relabelling and the re-keying's addressing proved, and the
    sources organized into modules
*
  * Acceptance
  * Met
:::

* The identity-bearing payload and the format of identifiers, frozen
  before durable identifiers are published.
* The node-digest rule, the hash function and its version tag, if
  {ref "definitions-and-images"}[Definitions and images] did not fix
  them.
* Geb: the hash, compared with known answers from the host binding. The
  kernel has no operations on the bits of a word, so the hash written in
  Geb computes BLAKE3's exclusive or, rotations and addition modulo
  `2^32` by arithmetic on natural numbers; the Lean the compiler emits
  runs the host binding in its place at a list of bytes, proved in Lean
  to compute what it computes
  ({ref "speed-and-second-host"}[Speed and a second host]).
* Geb: the migration from positions to digests, the tree of modules,
  and the re-keying of annotations.

Acceptance: a rename leaves every digest unchanged, a changed
dependency changes the digests of its dependents, and running the
migration twice changes nothing.

In Lean, `Geb/Prototypes/Kernel/Blake3.lean` is the host binding of the
hash, tested against the official vectors, and
`Geb/Prototypes/Kernel/Identity.lean` defines the varint, the
multihash, the CIDv1 of codec `raw`, the payload
`(geb-def/v1 geb-kernel/v1 (imports …) body)`, the migration and the
linker. A payload's imports are the CIDs of the definitions its body
refers to, each once, in the order of their first references, and its
body refers to them by their positions among the imports. The theorem
`migrate_link` states that the migration of a linked bundle of payloads,
each derived from the payloads before it, gives those payloads back,
and `migrate_idem` that running the migration twice changes nothing;
`GebTests/Prototypes/Kernel/Identity.lean` checks the three conditions
of acceptance on examples and on the stage-0 compiler. In Geb,
`bootstrap/blake3.geb` computes BLAKE3 by arithmetic, and
`bootstrap/identity.geb` a payload, its
canonical bytes and CID, the migration and the linker; the same tests
compare each with Lean's, and check in Geb that migrating a linked bundle
gives back its payloads.

`Geb/Prototypes/Kernel/Annotation.lean` keeps annotations in a table
keyed by a definition and a vertex of its term, the path of child
positions from the root. The migration relabels the leaves of references
and moves no vertex (`migrate_shape`), so a key re-keyed from a
definition's position to its payload's CID with the same vertex addresses
the same node of the payload's body (`valid_rekey`). Names are such
annotations: the name a definition is declared under, at the root of its
term, and the name written at each reference, at the reference's vertex.
The table is a relation, definitions with equal payloads sharing a CID
and keeping each its own notes. `bootstrap/identity.geb` computes the
same table, and the tests compare it with Lean's. Comments re-key in the
same way once their attachment, a redecoration of the trivia, places
them at vertices of the core.

The modules of a program form a tree, the root block its root, which
the elaboration of modules records ({ref "modules"}[Modules]). A module is
identified by the CID of its payload `(geb-module/v1 (members…)
(exports…))`, its members in order, each a definition by its CID or a
module nested or instantiated in it by the module's CID, and its exports
by the CIDs of the definitions they denote; the identifiers are computed
from the leaves up (`Geb/Prototypes/Kernel/ModuleIdentity.lean`, and in
`bootstrap/identity.geb`). A module's name and the names of its exports
are annotations, keyed by the module's CID and an export's position, so
renaming leaves every identifier unchanged, and a changed definition
changes the identifiers of the modules containing it, up to the root,
which the tests check. Type and numeral abbreviations are expanded where
they are used and have no identifiers of their own. Each source is a
module ({ref "modules"}[Modules]).

What the sections before the choice of machine fix for this one: the
reference node is
the kernel's constructor of label 23 over a definition's position in
its bundle, which the migration rewrites to a digest; the node-digest
rule is restated for rose trees with natural-number labels; and the
serializer written in Geb, `bootstrap/serialize.geb`, is the model for
the hash written in Geb.

Content identity follows the preservation of authoring information
({ref "authoring-compatibility"}[Authoring across bootstrap revisions]),
and in particular the strict encodings of {citet RFC9804}[], whose
canonical encoding gives the bytes a CID hashes.
The block of `docs/definitions.md` § Content identity is the starting
point of the payload that bears identity:

```
(schema version, semantic profile reference,
 import interface, export layout, definition bodies)
```

The profile fixes primitive identities, binding rules and the
interpretation of the representation; display names and comments stay
outside the payload; types and certificates are inside it when they
affect meaning, and a separately checked certificate of an identified
term is an artifact of its own. The payload's schema and its
interpretation are versioned separately from the hash algorithm.

* An identifier is a CIDv1 ({citet RatajBerjon2026}[]) of an actual
  serialized block, the identity-bearing payload in the canonical
  encoding, with the codec of that block
  ({ref "source-tools"}[Source and its tools]); its multihash
  ({citet BenetSporny2023}[]) is of BLAKE3 (the decision on identity).
  A structural digest of the Merkle kind is not presented as the CID of
  unrelated exchange bytes. The table of multicodecs
  ({citet Multiformats2026}[]) names no code for canonical
  S-expressions. The codec is `raw`, `0x55`, over the canonical bytes,
  until a code registered for Geb's blocks replaces it; `raw` declares no
  links between blocks, and `dag-cbor`, whose links the tools of the
  table's ecosystem follow, would hash bytes other than the canonical
  S-expressions. A change of codec gives new identifiers and no new
  format, the CID naming its codec. The tags of
  `docs/concrete-syntaxes.md` § Structural content-addressing
  specification are not used: the payload is hashed whole, not node by
  node. A local store of canonical blocks suffices at first;
  networking, CAR archives, digests per node and deduplication across
  graphs are features of storage for later.
* This is structural identity, not semantic identity: renaming bound
  variables leaves the resolved representation unchanged, while
  inlining, changing a derived operation or choosing another proof
  usually does not, and semantic equivalence belongs to checked
  certificates. Equal finite digests prove nothing about unbounded
  trees: retrieved content is verified, payloads are compared before
  objects are identified, and an identifier associated with conflicting
  payloads is rejected.
* A member of a block of several members is referred to by the block's
  digest and its validated export direction, where Unison uses an index
  into a recursive component.

Identifiers live above the kernel. A definition's payload refers to the
definitions it depends on by their CIDs, and the kernel goes on reading
a reference as a position in a bundle: a linker, given the payloads a
program needs, orders them by dependence and replaces each CID by the
position of the definition it identifies, a relabelling proved in Lean
to preserve the payloads, so the kernel, its checkers, the translation
into the metalogic and their proofs are unchanged. A position is then a
property of one linked bundle, never a globally meaningful integer. The
migration to digests runs in the order of dependence, rewrites the
constructor of external references, produces a map from old references
to new, and re-keys annotations with it; a later change of algorithm or schema computes new
identifiers without promising equal ones. The traversal follows the
grammar: a data tree inside a quotation may contain the label of the
reference constructor without being a reference, as the substitution
traversal of `Geb/Prototypes/Kernel/Subst.lean` already treats
quotations apart from term children, and reflective code values need an
identified schema and a transport of their own. A digest literal in
source, pinning a dependency as Unison's `#…` does, is a hexadecimal or
base-64 atom of {citet RFC9804}[] that Geb's grammar reads as a
reference.

With content identity a file is a view: a qualified name names a
definition's digest, and a program's order is the order of its
references. The manifest of a program
({ref "files-editions"}[Files, editions and the host boundary]) migrates
mechanically into that; names being unique, a file resolves alike in
every program that includes it. Content identity also gives incremental
compilation, a cache per definition keyed by digest, which is a reason
to take it early, though not one of format.

## Authoring across bootstrap revisions
%%%
tag := "authoring-compatibility"
%%%

:::table +header
*
  * Step
  * State
*
  * Checked filling of one contextual term hole in Lean
  * Complete
*
  * Source documents keeping comments, their retraction and the formatter
  * Complete, and adopted over `bootstrap/`
*
  * The authoring profile and the importer, the kernel's readers reading
    it and rejecting duplicate and ambiguous names
  * Complete
*
  * The strict encodings of RFC 9804
  * Complete: the readers of every spelling of their atoms, the
    canonical, basic transport and advanced encodings and the strict form
    of documents, with the retraction
*
  * Modules with parameters, imports and export lists
  * Complete: the elaboration of modules, imports, export lists, named
    telescopes and parameters of sorts, operations and certificates, in
    Lean and Geb; the sources organized into modules without the
    prefixes that avoided collisions or the copies of one function at
    several element types; and the checking of certificates'
    obligations and theorems about modules with parameters, proved at
    each instance. A theorem proved once over a module's parameters is
    deferred until after the bootstrap
    ({ref "proposition-parameters"}[Propositions as module parameters])
*
  * Diagnostics naming the failing definition
  * Complete
*
  * The `geb` editor language with Mike's Paredit
  * Complete
*
  * Manifests with editions
  * Complete. The soundness development reads its ordered sources from
    `bootstrap/datatype-soundness.manifest` in
    `GebTests/Prototypes/FreeTopos/DatatypeBase.lean`.
*
  * A durable document with versioned profiles
  * Complete for manifest-based developments. Some stage tests read
    individual source fragments with `include_str`.
*
  * The markup and conventions of comments
  * Complete
*
  * The syntax of statements and proof scripts
    ({ref "proof-scripts"}[Proof scripts and certificates])
  * Complete over the kernel's types and the internal language's, in
    object variables: contexts, hypotheses, citations of earlier theorems
    and of imported documents, the tactics of reduction, search,
    extensionality, the induction and case analysis of lists, the case
    analysis of coproducts and trees, the rewriting under a test, the
    induction on trees with the hypothesis at each child, the instances of
    hypotheses and implications, the alternative of two scripts, the
    case analysis of a bitstring to a number of bits with the scripts of
    its labels, the uniqueness of folds with premises that scripts prove,
    the instances of theorems, rewriting under masks and the case analysis
    of tests' values, abbreviations and the normal form of a theorem's
    companion, saved certificates and replay from Geb source
    ({ref "first-authoring"}[Writing a first Geb development]), the
    developments of the lemmas of trees, of weakening, of substitution and
    of the expansion's identity on kernel forms among them, and, in
    version 4, the natural numbers, the definitions a development
    declares and the induction on a natural number, in which the
    development of the evaluator's fundamental lemma is begun, the lemmas
    of the addition that counts its fuel
    ({ref "definition-scripts"}[Definitions and natural numbers]); version
    5 adds formula statements, every connective as a term, logical scripts
    and explicit application of formula theorems, with saved certificates
    and durable conversion ({ref "formula-scripts"}[Formula statements and
    proofs]); and version 6 adds the scripts that reduce a hypothesis,
    compare a goal with one and cite a theorem as a hypothesis, in which
    the evaluator's fundamental lemma is stated and proved
    ({ref "reduction-scripts"}[Reductions and cited theorems in formula
    proofs]); and version 7 adds statements over the datatype language,
    its types and terms compiled after the program's sources and each
    statement read as that of its erasure, a binder naming the hypothesis
    that its variable is a member of its datatype, in which the library
    states theorems over its datatypes
    ({ref "typed-statements"}[Statements over the datatype language]); and
    version 8 adds the case analysis of a member of a datatype, a tactic
    of the prover written in Geb proved to agree with its Lean prototype,
    in which the library proves theorems about the members of its
    datatypes ({ref "member-cases"}[The case analysis of a member of a
    datatype]).
    The datatype language's soundness at an atom is ported from Lean to
    Geb scripts
    ({ref "datatype-atom"}[The soundness of the datatype language at an
    atom]). The list document imports the atom document and proves the
    cases of quotation, the empty list, the conditional, list construction,
    the two projections, pairing and binding.
*
  * `let*` and `cond`, expanded in the elaboration of modules, and the
    sources written in them
  * Complete
*
  * The syntax of holes, the suspending checker of holes in kernel programs and
    the display of their obligations
  * Complete
*
  * Holes in proof scripts and the report of goals
    ({ref "proof-holes"}[Holes and goals])
  * Complete: a hole stands where a script stands, and each hole and each
    step of a script that fails is reported at its place with its goal, a
    statement the document reads, the theorems after it proved under its
    theorem. The prover reports these goals. The separate proof-hole checker
    in Lean and Geb can translate open sketches to conditional conversion
    certificates ({ref "typed-holes"}[Typed holes])
*
  * The cache of a development
    ({ref "proof-cache"}[The cache of a development])
  * Complete: `prove` and `check` resume a development from the cache of
    an earlier run, a theorem whose statement and script the cache has,
    proved, being taken after unchanged statements where its transitive
    definition dependencies are unchanged, and checked elsewhere, the
    entries it cites
    renumbered and, under a changed program, the definitions it names at
    their places in that program; a certificate replays before it is
    written, with a cache as without one, and `transport` carries a
    certificate to a changed program in which it replays
*
  * Documentation as literate pages
  * A first inclusion is complete: source comments rendered by Verso,
    checked examples, resolved references and proof replay during the
    manual build. Richer navigation and expression-level prose: deferred
    until after the bootstrap
*
  * The record of elaborated definitions
  * Complete for the first development outside the compilers: the image,
    elaborated definitions, certificate, canonical source documents and
    pinned inputs under `examples/authoring/record/`; the reusable workflow
    `scripts/preserve.py` retains manifest-based developments in immutable
    records, checked without proof search and compared with current sources,
    with a layered development under `examples/roundtrip/`. The command
    `preserve.py migrate-proof-v2 OLD NEW` exercises migration from proof-source
    version 1 to 2: the same certificate payload replays under both versions,
    the decorated document is retained except for its version atom, and a new
    record retains the unchanged compiled program and identifies its predecessor.
    The saved-value fixture migrates both constructors of `Signal.Light`
    across a change to their order in edition 0.
*
  * The datatype language's completion
    ({ref "datatype-completion"}[The datatype language's completion])
  * Complete
*
  * Hygienic elaboration, explicit assembly and patterns
  * Complete: hygienic elaboration, patterns, and explicit assembly, by
    the manifests and the linker
    ({ref "files-editions"}[Files, editions and the host boundary],
    {ref "content-identity"}[Content identity])
*
  * Polymorphic definitions
    ({ref "polymorphic-definitions"}[Polymorphic definitions])
  * Complete: type parameters of a definition's, a function's and a
    datatype's own, supplied at each use, instantiated by module
    elaboration and checked at opaque arguments where they are declared
*
  * Early in writing: holes in the datatype language, located diagnostics
    and the typed enumerator
  * Diagnostics at the line and column of a declaration or of a theorem,
    in the editors through `geb-author check`: complete; kernel typing
    failures inside expressions, with expected and actual types: complete
    for kernel program prefixes, including modules and `defn`. Holes in the datatype language
    and located diagnostics of its typing, with the types before their
    erasure: complete, by a pass of the host over the forms the expansion
    writes. The typed enumerator tries local variables and nested applications of datatype
    constructors and functions, supplies the type arguments of generic calls, and checks all
    examples; given a proof document, it proves the document's theorems about each filling:
    complete
*
  * Navigation and its index
  * Complete for definitions, hover, outlines, workspace symbols, scoped
    completion and recovery on unsaved authoring documents. Queries reuse
    parsed documents and the index preceding the first changed input. A
    general Language Server Protocol interface and tree-sitter support
    wait on clients that need them.
*
  * The further requirements
    ({ref "further-requirements"}[Further requirements])
  * In progress: each has its contract and its state stated, with what
    remains; reproducible builds are complete for a recorded
    development, and no remainder is information a source supplies. The
    proofs the verification boundary requires are complete; every other
    remainder is deferred until after the bootstrap
*
  * Acceptance
  * Met. The documented examples compile, convert and replay. The downstream client
    imports the library manifest, requests files and migrates a saved setting.
    The editor tests check that an ill-typed edit to the imported library is reported
    ({ref "downstream-authoring"}[A Geb library and its downstream application]).
:::

Programs written during the bootstrap require preservation of their
authoring information as well as their denotation. This section states
what must be fixed about Geb's source and its authoring tools before most
of Geb's code is written in Geb, so that every later change of format or
implementation is a mechanical, provable translation: the compatibility
contracts, the concrete syntax, comments and documentation, names, files
and the host boundary, editor tooling, typed holes and synthesis; content
identity is the section before. The survey's sections on source and its
tools and on holes and search supply the prior art, the survey of
concrete syntaxes (`docs/concrete-syntaxes.md`) the constructions of
syntax and annotation, and `docs/definitions.md` those of blocks, linking
and addresses.

A later change of format is a mechanical, provable translation exactly
when the source written now records every piece of information a person
supplies, the reading of that source is fixed by a recorded version, and
every artifact that persists has a versioned contract. Whatever a program
can compute from the source, digests, addresses, the separation of
comments from code, highlighting, rendered documentation, reports of
holes and synthesized terms, can be added later without touching what was
written. The work to do first:

1. Read comments and empty lines as data, decorations of the trees read
   of the same kind as declaration and binder names, prose, examples and
   links
   ({ref "source-documents"}[Source documents and the formatter],
   {ref "documents-annotations"}[Documents and annotations]).
2. Write source in the syntaxes of {citet RFC9804}[]: its canonical and
   transport encodings for exchange, hashing and signing, its advanced
   encoding, and a Geb authoring profile extending the advanced encoding
   by line comments and UTF-8 in strings, all four reading into one
   document type ({ref "rfc9804-syntaxes"}[The syntaxes of RFC 9804]).
3. Make name resolution a function of recorded data: a manifest per
   program, rejection of duplicate and ambiguous names, a separator of
   qualified names, and hygienic generated names
   ({ref "files-editions"}[Files, editions and the host boundary],
   {ref "modules"}[Modules]).
4. Record what an author knows of types and organization: the datatype
   language's completion, with datatype names as exact types checked at
   every use, explicit representation and decoding, opaque type
   parameters and the soundness of the typing, and modules with
   parameters, imports and export lists. Which datatype a value belongs
   to, and which definitions a module exports, are information no tool
   recovers later ({ref "datatype-completion"}[The datatype language's
   completion], {ref "modules"}[Modules]).
5. Pin elaboration as well as syntax: an edition per program, and a
   committed record of each program's elaborated definitions compared in
   continuous integration ({ref "files-editions"}[Files, editions and the
   host boundary]).
6. Version every interface that persists: document and core schemas,
   semantic profiles, datatype encodings, certificates and host protocols
   ({ref "further-requirements"}[Further requirements]).
7. Write comments in Verso markup, with explicit links for references to
   code, since links cannot be added mechanically to prose written
   without them ({ref "documentation"}[Documentation]).
8. Write statements and proof scripts in Geb source, since a script is the
   durable form of a proof and no program computes it from a certificate
   ({ref "proof-scripts"}[Proof scripts and certificates]).
9. State which steps of the pipeline are proved and which are tested
   ({ref "compatibility-contract"}[The compatibility contract],
   {ref "verification-boundary"}[The verification boundary]).

Content storage, a network of identifiers and additional editor protocols
derive from the source and follow their consumers. The editor already
derives navigation and hover from the document.
`Geb/Prototypes/Kernel/Document.lean` supplies the document type and the
verified formatter used by `geb-fmt`. `Geb/Prototypes/Kernel/Hole.lean`
supplies checked filling of a contextual hole.

### The compatibility contract
%%%
tag := "compatibility-contract"
%%%

For a syntax with parser `p : C → Option D` and printer `q : D → C`, the
required equation is `p (q d) = some d`: the parser retracts the printer.
Parsing followed by printing is then a partial idempotent, and the
printer is injective; `Geb/Prototypes/ConcreteSyntax.lean` proves both
consequences once. For two syntaxes of one document type,

```
migrate₁₂ c = (p₁ c).map q₂
(migrate₁₂ c).bind p₂ = p₁ c
(migrate₁₂ c).bind migrate₂₃ = migrate₁₃ c
```

follow from the destination's retraction alone. A migration preserves the
parsed document, not its whitespace; a formatter chooses a normal layout
while preserving every name, comment and link the document type holds.

A change of the document or core schema needs a computable map and its
preservation theorem: for a document migration `M`, a core migration `m`
and erasures `erase₁`, `erase₂`,

```
erase₂ (M d) = m (erase₁ d).
```

Widening a grammar is the case in which `M` is an embedding and `m` the
identity. A lossless change needs an inverse or a retained representation
of the old information. Three conditions make migration available:

* completeness of the document type: whatever a person wrote that it
  omits is lost by every migration (`docs/concrete-syntaxes.md` § The
  laws must be lifted to the annotated level);
* determinism of the reader relative to recorded context: a migration
  replays the old reader, its rules of resolution included, and whatever
  the reader consults, such as the order in which files are joined, is
  recorded;
* an image in the new edition for every old document.

Two consequences follow. Restrictions cost little before code exists and
much after, and extensions the reverse, so the grammar is made as narrow
as present code requires. And a feature may be deferred when its data is
a function of the document.

Until the bootstrap completes, a change to edition 0 converts the
bootstrap sources with it (the decision on conversion). A separate
project pins the revision it builds with and retains its documents and
checked artifacts for comparison when it adopts the change. Conversion
is mechanical where the contract above permits it. The languages admit
exactly what the mathematics states: no implicit coercion, no silent
conversion, no convenience that makes a term differ from the mathematical
object it denotes. Editions and importers exist
to make conversions mechanical and to state what a conversion preserves,
not to keep old code in use.

Universal properties fix the interpretation up to the relevant
isomorphism, or equivalence where categories are compared. They supply
no serialized schema, executable migration, source location or bound on
cost. A replacement implementation provides the comparison and shows that
interpretation commutes with it; where representations of input or
output change, the maps of observation commute as well.
`docs/definitions.md` § Content identity separates equality of
presentations from equality of their denotations in the same way.

Libraries need their own contract. Two sound provers may return
different certificates, or succeed on different inputs; soundness does
not make them equal as Geb functions returning certificates. A
replacement keeps the old dependency available or is proved equal for the
observations its interface permits. Hiding a certificate behind a proved
abstraction permits changes of its representation; promising only some
checked witness does not erase differences a client can observe. The
prover's public contract is therefore any checked certificate of the
statement, behind an abstraction clients may check or cite but not
inspect, and exact agreement with the Lean implementation is a milestone
of the bootstrap, not a choice of that public contract (the decision on
libraries).

The compatibility policy covers accepted programs of a named profile. A
program that depended on an implementation error may admit no migration
to the corrected meaning preserving its semantics: its source and
compiler profile are kept, the discrepancy is identified, and a repair is
decided explicitly. Neither a universal property nor a converter infers
which behavior the author intended.

The verification boundary is tracked through the whole pipeline.
Soundness of the metalogic's checkers and their agreement do not prove
the reader, the serializer, the code generator, the host compiler or the
file driver correct, and the bootstrap's fixed points, byte for byte, are
evidence against regression, not preservation theorems. Which steps are
proved and which tested is stated explicitly, the agreement of the word
codec with the wire form, tested and not proved, among them
({ref "verification-boundary"}[The verification boundary]).

### The sources and what the guarantees leave out
%%%
tag := "authoring-state"
%%%

Geb specifies an abstract syntax with a retraction to each concrete one,
and its semantics by universal properties: the first protects the kernel
term and the second its denotation. Four things lie outside both.

1. Content that is not a kernel term: comments, names of bound variables,
   abbreviations and layout. A retraction at the level of kernel terms
   prints `app (lam A b) e` where a person wrote `let` or `defn`, and
   loses numeral abbreviations such as `Label.app`, which the reader
   expands before resolution. The formatter's retraction therefore
   belongs at the level of documents; the retraction at the level of
   kernel terms, the printer for the kernel's readable syntax, serves
   generated code and decompilation.
2. Elaboration. The datatype language is defined by a Geb program,
   `bootstrap/stage1/datatype.geb`, and its encoding, the constructor of
   position `i` as the node of label `i` over its fields, `&` taking the
   remaining children, is observable: sources use it directly, as
   `bootstrap/free-topos/base.geb` does for optional trees. A revision of
   the expansion changes the meaning of existing source while every
   universal property still holds. Elaboration need not be invertible,
   since a printed expansion cannot recover the author's abstractions:
   the authoring document is kept beside its elaborated result, and the
   elaborator is versioned ({ref "files-editions"}[Files, editions and the
   host boundary]).
3. Proof scripts. A proposition of the metalogic keeps its meaning, but a
   tactic script is a program for one prover
   ({ref "proof-scripts"}[Proof scripts and certificates]).
4. Organization: which definitions form a program, their order, files,
   sections and modules, recorded in the program's manifest
   ({ref "files-editions"}[Files, editions and the host boundary]).

The components that bear on authoring, and their contracts or
limitations:

:::table +header
*
  * Component
  * Contract or limitation
*
  * The kernel reader, `Geb/Prototypes/Kernel/Reader.lean`, and its Geb
    counterpart, `bootstrap/reader.geb`
  * Read the authoring profile, including quoted atoms, resolve definition
    names to bundle positions and binders to de Bruijn indices, and expand
    abbreviations. The term and program printers have retraction laws
    ({ref "kernel-in-lean"}[The kernel runs in Lean]).
*
  * Source documents, `Geb/Prototypes/Kernel/Document.lean`
  * Read comments and empty lines into a document conservatively over the
    kernel reader, and print it at any layout with a proved retraction.
    `Geb/Prototypes/Kernel/SourceAnnotation.lean` associates binder names
    and comments with kernel declarations. Full correspondence through
    module and datatype elaboration remains.
*
  * Canonical S-expressions, `Geb/Prototypes/CanonicalSExpr.lean`
  * Proved retractions for the presentations of trees over a finite
    alphabet; the generic renderer counts characters, so its conformance
    to {citet RFC9804}[] holds for ASCII atoms.
*
  * Readable S-expressions, `Geb/Prototypes/ReadableSExpr.lean`
  * A proved syntax of rose trees labelled by numerals, distinct from the
    kernel reader and from the advanced encoding of {citet RFC9804}[].
*
  * Definition vertices, `Geb/Prototypes/Definition/Vertex.lean`
  * Selection of subterms, composition of addresses and their laws: a
    basis for addressing occurrences.
*
  * Images, `Geb/Prototypes/Kernel/Image.lean`
  * A versioned bundle keeping definition names, without binder names or
    comments; the word codec's agreement with the wire form is tested,
    not proved.
*
  * The file driver, `Geb/Prototypes/Kernel/Command.lean`
  * Joins ordered source files with a newline; file operations stay in
    the host.
*
  * The Lean emitter, `bootstrap/stage1/lean.geb`
  * Emits definitions under their names with a generated module comment;
    variables are named by depth, and author documentation and source
    spans are not carried.
*
  * Contextual hole filling and checking, `Geb/Prototypes/Kernel/Hole.lean`
    and `Geb/Prototypes/Kernel/Holes.lean`
  * Lean checks and fills a contextual hole with theorems for its typing
    and denotation. The kernel hole checker reports obligations to the CLI
    and editor ({ref "typed-holes"}[Typed holes]).
:::

The following observations describe the sources and reader at revision
`b3aa139a`, before the authoring profile, manifests and content identity.
They identify what the importer had to preserve.

* The 21 files under `bootstrap/`, of about 250 kilobytes:
  * use atoms from `[A-Za-z0-9.&-]` only, each a numeral, an identifier
    beginning with a letter, or `&`;
  * contain only whole-line comments: a header per file followed by an
    empty line, blocks immediately before a top-level form, and blocks
    immediately before a sub-form, the last all in the chains of
    conditionals of `bootstrap/goedel-t/equations.geb` but for one each
    in `bootstrap/stage1/lean.geb` and `bootstrap/goedel-t/prove.geb`;
  * have comments whose only character special in Verso or Markdown
    markup is a single `_`;
  * form programs, joined as the host driver joins a manifest's sources,
    without a duplicated name.
* That reader resolved a duplicated definition name to the first
  definition, and a duplicated `deftype` or `defnum` to the latest, and
  it substituted numeral abbreviations into binder names, `expandNums`
  running before resolution. No source in that corpus relied on these
  rules.
* Dependencies between files were recorded in prose only ("Requires the
  prelude, the reader and the checker").
* The design for content identity specified the node-digest rule, the migration from
  positions to digests and the annotation tables keyed by vertex
  ({ref "content-identity"}[Content identity]), with identifiers as CIDs
  whose multihashes are of BLAKE3 (the decision on identity).

### Source documents and the formatter
%%%
tag := "source-documents"
%%%

A document, written in the authoring profile
({ref "rfc9804-syntaxes"}[The syntaxes of RFC 9804]), is read into
S-expressions with comments
({name}`Geb.Kernel.Document.SExpr`), rose trees whose nodes are atoms and
lists, each decorated ({name}`Geb.RoseTree.Decorated`, the decision on
annotations) with its trivia ({name}`Geb.Kernel.Document.Trivia`): the
comment lines before the node, each with whether an empty line precedes
it, whether an empty line precedes the node itself, and, for a list, the
comment lines before its closing parenthesis; the comment lines after the
last S-expression belong to the document
({name}`Geb.Kernel.Document.Doc`). An empty line is a flag, as gofmt and
ormolu keep at most one empty line between items. Placing each comment by
its position is a rule of the syntax, so reading and printing keep their
retraction, while which definition a comment documents is a redecoration
outside them ({ref "documents-annotations"}[Documents and annotations]).
The lexer reads one character per byte, as the kernel's readers do, so
atoms and comments keep their bytes. The kernel's reader of the seed,
{name}`Geb.Kernel.readSExps`, is this reader with the decorations erased.

Two theorems hold, neither depending on `Classical.choice`:

* {name}`Geb.Kernel.Document.readDoc_print`:
  `readDoc (print L d) = some d` at every well-formed document and
  every layout `L`, a function from the positions of tokens to a choice
  of line break and indentation. The separator before a token is a fixed
  function of the token before it, the token and the layout's choice
  ({name}`Geb.Kernel.Document.sepFor`), and the lexer is proved correct
  for every sequence of separators so formed, so the layout policy is
  outside what is proved.
* {name}`Geb.Kernel.Document.format_format`: the formatter
  {name}`Geb.Kernel.Document.format`, the executable `geb-fmt`, is
  idempotent.

Measured on a copy of the files under `bootstrap/`:

:::table +header
*
  * Check
  * Result
*
  * Formatting all files
  * 0.11 s
*
  * `geb-fmt --check` after formatting
  * No file changes
*
  * Stage-0 image from formatted sources, built by the seed
  * The original's, byte for byte
*
  * Stage-1 image from the formatted compiler, built by the stage-0
    compiler
  * The original's, and `bootstrap/compiler.img`, byte for byte
*
  * Lean emitted by `bootstrap/compiler.img` from the formatted compiler
  * `bootstrap/lean/GebBoot.lean`, byte for byte
*
  * parinfer 3.13.1, Paren Mode and Indent Mode, on formatted files
  * No file changes
*
  * parinfer on the files as written
  * 16 files changed by Paren Mode, 15 by Indent Mode, and an Indent Mode
    error in `goedel-t/prove.geb`
*
  * Lines beyond 100 columns after formatting
  * 17, all comments in the chain of conditionals of
    `goedel-t/equations.geb`
:::

The layout policy ({name}`Geb.Kernel.Document.planStep`,
{name}`Geb.Kernel.Document.planElem`) is the decision on layout: a list
that fits on one line is written on it; otherwise its elements fill the
first line while they fit, the parentheses that close after them
included, and the rest begin lines of their own indented past the list's
opening parenthesis, by two columns after an atom at its head and by one
otherwise. An element that does not fit is not hung on the current line:
a body's indentation then depends on its depth of nesting alone, so
renaming a definition changes one line of a diff rather than every line
of the body, and a chain of nested forms indents by two columns a level
rather than by the width of everything before it. Its output meets
parinfer's invariant ({ref "source-tools"}[Source and its tools]). The
written files place a nested `let` or conditional at its parent's
indentation, which parinfer's Indent Mode reads as closing the parent.
The same cause produces the long lines: the kernel's binary conditional
and single-binding `let` make chains nest, and nesting is indentation
under any layout parinfer admits; the forms `let*` and `cond`, in which
the sources are written, remove both ({ref "modules"}[Modules]).
Parinfer's Paren Mode, which
never changes the tree, would also serve as a formatter, but without
proofs for Geb's grammar; the formatter here has its proofs.

The sources' convention of comments is kept as it stands: whole-line
comments, a block of comments immediately before a form documenting it,
and a block followed by an empty line being prose. The graded semicolons
of Common Lisp's style (the HyperSpec, section 2.4.4.2) serve if headings
and documentation must be told apart without empty lines. The formatter
reads a comment after code on the same line and moves it before the next
item. A comment as the last element of a list is excluded, being the one
construct parinfer cannot lay out stably: the prototype prints the
closing parenthesis of such a list at the start of a line, which
parinfer rejects, and no file has one.

`GebHost/Navigation.lean` finds the comments preceding a declaration or
its note and displays them on hover. Relating source annotations to core
vertices through datatype expansion is a separate step
({ref "documents-annotations"}[Documents and annotations]).

### The syntaxes of RFC 9804
%%%
tag := "rfc9804-syntaxes"
%%%

Geb's source is written in the syntaxes of {citet RFC9804}[] (the
decision on concrete syntax), whose encodings the survey describes
({ref "source-tools"}[Source and its tools]). Four syntaxes read into one
document type:

* the canonical encoding, for exchange, hashing and signing: a
  definition's digest is taken over the canonical bytes of its
  identity-bearing payload ({ref "content-identity"}[Content identity]),
  and the canonical bytes of a source document identify the document;
* the basic encoding for transport, completing conformance;
* the advanced encoding, strictly as specified, printed when a
  conforming readable file is wanted;
* a Geb authoring profile, in which source is written by hand: the
  advanced encoding with its extensions, `;` line comments, read as items
  of the document ({ref "source-documents"}[Source documents and the
  formatter]); UTF-8 and line breaks inside quoted strings; numerals as
  bare runs of digits; `&` as a token; and `?name` as shorthand for the
  form `(hole name)`. Each extension is unambiguous against the advanced
  grammar, so every strictly conforming advanced file is a file of the
  profile. The profile is not called RFC 9804.

The strict encodings have no comments, so they carry each node's
decoration, its comments and empty lines among it, as an annotation
form among the node's children, a list headed by a reserved token such
as `*ann`, as the annotated examples of
`docs/concrete-syntaxes.md` § One tree, every recommended encoding do; a
list of code headed by that token is excluded, so that annotation and
code are never confused. A strict quoted string escapes each non-ASCII
byte and line break, and a canonical verbatim atom holds the bytes as
they are, so prose passes through every syntax unchanged.

Each syntax's printer is a section of its parser into the document type,
so the migrations among the four are those of the compatibility contract:
each preserves the parsed document, and they compose. The four share
code as far as their grammars allow:

* the document type and its well-formedness, and the encoding of
  comments and empty lines as annotation forms;
* the choice of an atom's spelling from its bytes: a token where one is
  legal, else a quoted string, else a hexadecimal or verbatim atom;
* the decimal layer of length prefixes, which verbatim atoms and quoted
  and hexadecimal atoms with lengths share, and which `Csexp.decOf` and
  `Csexp.digitsVal` implement already;
* base-64, for the transport encoding and for base-64 atoms;
* escaping and its inverse, parameterized by the bytes a profile admits
  unescaped;
* the loop over a list's elements (`Rose.parseChildren`);
* for both advanced syntaxes, the lexer and printer of the source
  documents, with its separators chosen by the layout;
* the generic corollaries of the retraction law, proved once in
  `Geb/Prototypes/ConcreteSyntax.lean`.

The authoring profile's reader and printer are constructed in Lean
({name}`Geb.Kernel.Document.readDoc`,
{name}`Geb.Kernel.Document.print`), with the retraction at every layout
({name}`Geb.Kernel.Document.readDoc_print`), and the seed reads the
profile ({name}`Geb.Kernel.readSExps`). Its reader reads every spelling
of an atom of the advanced encoding, verbatim, quoted, hexadecimal and
base-64, each with or without a length, which its bytes must match, so
every file of the advanced encoding without display hints is a file of
the profile. The canonical encoding, written by
{name}`Geb.Kernel.Document.canonOf`, reads back to every well-formed
S-expression ({name}`Geb.Kernel.Document.readDoc_canonOf`); a document
is written in a strict encoding as one S-expression, its decorations as
annotation forms headed by `*ann` inside a list headed by `*doc` whose
second element is a header, the profile of a durable document
({ref "files-editions"}[Files, editions and the host boundary]), and
read back with it from its canonical encoding
({name}`Geb.Kernel.Document.readStrictDoc_printCanonDoc`) when no list
of it is headed by the atom `*ann`; the basic transport encoding is read
from the canonical one or from its base-64 form between braces
({name}`Geb.Kernel.Document.readBasic`) and written as the canonical
one. The heads `*ann` and `*doc` are reserved names. The Geb reader
reads the same spellings. The advanced encoding
({name}`Geb.Kernel.Document.printAdvancedDoc`) writes the strict form's
tokens laid out as the formatter lays out source, a token bare and every
other atom quoted with escapes of ASCII alone, spellings that the
profile's printer shares as instances of one parameter
({name}`Geb.Kernel.Document.Spelling`); a document is read back from it
({name}`Geb.Kernel.Document.readStrictDoc_printAdvancedDoc`). Text is
bytes, one character to a byte as the hosts read files, so UTF-8 is read
as its bytes, and both readers reject a character beyond a byte; their
escapes and encoded atoms denote bytes, so every document read is of
bytes, and the condition of bytes in the retractions' well-formedness is
no restriction on what is read.
The `.geb` sources were written in a legacy syntax, the kernel reader's,
whose atoms were any characters but whitespace, parentheses and the
semicolon. They were files of the profile already but for two names
beyond ASCII, which were renamed, so the importer is the profile's
reader itself; its acceptance, that the sources compile to the same
checked bundles with names and comments kept, is that of the fixed
points, and every source is a fixed point of the profile's formatter.
The Geb reader, `bootstrap/reader.geb`, reads the profile as the seed
does, rejecting the same texts and the same declarations; the stage
tests compare the two on programs with quoted atoms and their escapes,
comments, holes, the spellings the profile does not admit, and reserved
and repeated names.

An identifier can be written bare when it is a token of {citet RFC9804}[].
A name beyond ASCII is a quoted atom. The authoring reader keeps its UTF-8
bytes and resolution compares names byte for byte. A precomposed letter
and its decomposed spelling can therefore name distinct definitions.
Requiring Unicode normalization form C for identifiers would be a
restriction of the edition's accepted sources.

Numerals, which no token spells, are bare runs of digits in the
authoring profile, unambiguous against the advanced grammar, in which a
digit begins a length only before `:`, `"`, `#` or `|`; the strict
printers write them quoted (`"0"`). The datatype language's `&`, not a
token character, is a token of the authoring profile, and the strict
printers write it `"&"`. A hole is the form `(hole name)`, of tokens
alone, in the document type and in every syntax, and the authoring
profile writes it `?name`, as a Lisp writes `'x` for `(quote x)`: the
profile's reader reads `?name` as the form, and its printer writes a hole
form of one argument as `?name`, deterministically, so the retraction
holds. The form extends where the prefix cannot: `(hole name T)` gives
an expected type, which a first implementation may require, and `(hole)`
an anonymous hole. No atom prefix is reserved, and the strict encodings
need nothing of their own; `hole` is a keyword that no definition may
shadow, as the names the expansions use must be
({ref "improvements"}[Improvements]).

Further:

* Atoms are byte strings preserved exactly; human names and prose are
  UTF-8, without implicit Unicode normalization. Whether an atom names a
  numeral, an identifier or a datum is decided by Geb's grammar, not by
  the S-expression layer, so a change of spelling changes no decoded
  bytes.
* A canonical file holding arbitrary bytes is not an editor buffer, since
  trimming whitespace or converting encodings corrupts a length-prefixed
  atom.
* Display hints are excluded, as {citet RFC9804}[] § 8 permits; format
  information is a field of the document, and hints accepted later keep
  their bytes.
* The existing canonical codec, `Geb/Prototypes/CanonicalSExpr.lean`, is
  proved over trees of numerals and counts characters, so its
  conformance holds for ASCII atoms; it is generalized to byte atoms and
  to lists of every shape, empty or headed by lists. The advanced
  encoding's parser and printer and the inverse of its escaping are new,
  the separators and lexer lemmas of the source documents carrying over.
* Kernel terms also have a canonical, versioned exchange format, the
  image ({name}`Geb.Kernel.writeImage`), compared by bytes in continuous
  integration.
* The syntax unification, one reader over the canonical data model with a
  quoted spelling for atoms that are not tokens, is this decision. In a
  quoted datum, an atom that is not a numeral contributes the leaves of its
  bytes to the list it is in, so the sources spell the atoms they compare
  with, the keywords of the reader, the expansion and the prover, as atoms,
  `(quote (1 let))` for `(quote (1 108 101 116))`, and the trees quoted are
  unchanged; a text of digits alone, which would read as a numeral, stays a
  list of its codes.

### Documents and annotations
%%%
tag := "documents-annotations"
%%%

Comments never reach the image, and the compiler reads the core tree
only, so their separation has no motive at compilation. Its motives are
identity, the digest excluding annotations; reuse of a checked core when
only documentation changes, whose benefit is to be measured; and a future
content store. Of the two arrangements of the survey
({ref "source-tools"}[Source and its tools]), the first is adopted: text
is primary, comments are data in it, and the separation into core and
annotations is derived when reading, in memory and in build artifacts.
The second, core and annotations as two authoritative artifacts, is
adopted when a store or editor provides the atomic updates, detection of
stale annotations and coordinated merging it needs, with a proved
conversion from the single document. The document keeps at least:

* declaration and binder names, ordered prose, links, examples, and the
  associations of source to core;
* unknown annotation fields of a known version, kept on read and write;
* everything that affects elaboration, type annotations and datatype
  encodings among it, in the checked input, since calling such
  information a decoration must not let its erasure change meaning.

The durable document is the text with its profile
({ref "files-editions"}[Files, editions and the host boundary]): its
links, examples and unknown fields are notes, S-expressions of the text
before the declarations they document, each associated with the path of
its declaration ({name}`Geb.Kernel.Document.notesOf`), and the core read
by the compilers is the text with its notes erased
({name}`Geb.Kernel.Document.erasedText`).

Annotations are decorations of the trees read (the decision on
annotations), one mechanism for comments, names, prose, links and every
later kind. The attachment is a redecoration, from the trivia the reader
decorates each node with to decorations in the vocabulary of
annotations, and erasing the decorations gives the core. The side table
`Vertex ⇀ Notes` is the same decoration presented apart from the tree,
a presentation with a proved correspondence, which separate hashes of
core and annotations use. Its keys identify occurrences relative to one revision
of a document or definition: two equal subtrees can carry different
comments, which a key made from their hash cannot distinguish, while
metadata meant for every instance of an equal definition uses that
definition's content identity; the two are different attachments
(`docs/concrete-syntaxes.md` § Wrapper model, environment model, and the
occurrence pitfall). A path means something only at its identified root,
and a change of representation transports paths. An edit of a program
can delete, duplicate or merge occurrences, so a migration of meaning
cannot place every comment: an explicit map of the edit is kept, or
unmatched annotations are kept for reconciliation, never attached to the
nearest equal subtree. A map of sources through elaboration is a
relation, one source form generating several core nodes. A store, when
one exists, keys annotations by the named entry, a core digest with its
names, as Yatima does, and checks shapes as Yatima's `unembed` does.

Addresses reuse the constructions of
`Geb/Prototypes/Definition/Vertex.lean`. A direction of the free monad
selects a variable leaf, a vertex any node; an export layout marks
exports as variable leaves deliberately, and an annotation on an internal
expression uses a vertex. Treating the two kinds of address as one loses
occurrences. Now: the vocabulary of addresses is recorded as those
vertices, with the root of each, and paths are checked on input wherever
a path is read; the compact wire spelling and a surface syntax for
navigation wait. Addresses become persistent only when a table keyed by
vertex is stored, which the arrangement adopted above never does, or when
a reference is a digest of a block with a direction, which blocks of
several members, absent from the kernel, need. A change of
representation supplies a transport of addresses with a proof that
selection commutes with it; an isomorphism of values alone does not
preserve a chosen set of addressable intermediate nodes. The finite
decorated trees serve the annotations: those of
`Geb/Prototypes/ConcreteSyntax.lean`, with their comonad laws, decorate
its binary syntax, and the same construction over the rose functor
decorates the S-expressions read; `docs/concrete-syntaxes.md` § The
document type is a μ, not a ν distinguishes them from the possibly
infinite cofree comonad. The strict encodings of
{citet RFC9804}[], which have no comments, write a node's decoration as
an annotation form among its children
({ref "rfc9804-syntaxes"}[The syntaxes of RFC 9804]).

### Files, editions and the host boundary
%%%
tag := "files-editions"
%%%

Files stay outside Geb's semantics: they organize writing and delivery,
and semantic dependencies are references to definitions.

* A manifest per program, one form of the authoring profile naming the
  program, its edition, the profile of its sources, its sources in order
  and its entry points,

  ```
  (program NAME (edition N) (document …) (sources PATH…) (entries NAME…))
  ```

  is read by the host driver, the tests, the formatter and the editor's
  navigation host (`Geb/Prototypes/Kernel/Manifest.lean`,
  `GebHost/Navigation.lean`).
  The programs' manifests are `bootstrap/*.manifest`. A program compiled a
  part at a time writes `(layers (NAME PATH…)…)` in place of its sources,
  as the metalogic does. A layer `(NAME (manifest PATH))` takes all the
  sources of the named manifest as one client layer, including sources
  of its dependencies, in the order it declares them. The client keeps
  its own entries. Each dependency uses the program's document profile.
  Paths in a dependency are relative to its directory. Repeated sources,
  repeated or cyclic manifest dependencies, and module names declared by
  two dependencies are rejected. The grammar is as narrow as present programs
  require: the fields stand in this order and nothing else is read. A
  source is resolved against the manifest's directory and may not leave
  it, so no scan of directories or working directory decides the order of
  binding implicitly.
* A document's profile,
  `(document (syntax authoring 0) (schema 0) (prose verso 0) FIELD…)`,
  is the field of a program's manifest after its edition, and the header
  of the `*doc` form of a document in a strict encoding
  (`Geb/Prototypes/Kernel/Durable.lean`). Its syntax, the schema of its
  annotations and the format of its prose are named and versioned
  separately. A host rejects a version it does not read and a field it
  does not read that `(crit NAME…)` requires, as the `crit` parameters of
  COSE ({citet RFC9052}[], § 3.1) and of JWS ({citet RFC7515}[], § 4.1.11)
  do, and keeps every further field as it is read. The schema's
  annotations are notes, `(note FIELD…)` before a declaration of a block,
  of fields `(example TERM VALUE)`, `(link geb NAME)`, `(link lean NAME)`
  and any other list headed by an atom, kept as it is read. The hosts
  erase the notes, and the comments before and inside each, before a
  compiler reads a source, so that a source without notes is compiled as
  it is written, and reject a malformed note or one that documents no
  declaration, naming the source. The profile, the notes, and the names
  and prose of the document survive reading, printing and conversion among
  the syntaxes
  ({name}`Geb.Kernel.Document.readStrictDurable_printCanonDurable`,
  {name}`Geb.Kernel.Document.readStrictDurable_printAdvancedDurable`).
  The check of comments resolves the links
  ({ref "documentation"}[Documentation]); evaluating examples belongs to
  documentation as literate pages.
* `geb-kernel build --manifest` and `geb-compile image|lean --manifest`
  compile a manifest's program and reject one that does not define its
  entry points; `geb-kernel join` writes its text, or that of its layers
  up to one of them, and `geb-kernel layers` lists its layers, for the
  scripts that run a compiler's image on them;
  `geb-kernel dependencies` lists the dependency manifests relative to
  the root manifest. `geb-fmt --manifest` formats the manifests and
  their sources. The tests read a
  program's text by the term `include_manifest` and embed a program by
  `geb_program`, from its definitions, whose exported definitions are the
  manifest's entries; a development of the metalogic about a program reads
  the program's definitions from its committed image
  ({name}`Geb.Kernel.definitionsOfHex`), which `scripts/bootstrap.sh`
  writes from the manifest
  ({ref "downstream-authoring"}[A Geb library and its downstream
  application]).
* The first linker keeps the present well-founded order, resolves each
  import to an explicit definition, rejects unresolved and ambiguous
  references, and checks the bundle; references by digest replace frozen
  positions later. General cyclic blocks and a canonical order of
  recursive components are unnecessary for the bootstrap's recursion by
  folds, and sorting the members of a cycle by their digests does not
  solve symmetric cycles.
* Generated names are made hygienic before a large library is written:
  module elaboration gives source binders private names before datatype
  expansion, and emitted Lean names escape injectively with global and
  runtime references qualified.
* Converting existing source replays the old resolver, so that the
  meaning to be re-expressed is known exactly, and the converted source
  then follows the new reader's rules, duplicates rejected; no present
  source has one.

The driver runs an entry on one input file and writes one output file,
both chosen by the caller (`geb-kernel run`), or runs a program that
chooses the files it reads and writes by requests (`geb-kernel interact`,
{name}`Geb.Kernel.Requests.next`). A program's step is applied to an
event and returns an action, each a tree in the representation of the
datatype language: a byte string is the node of label `0` over the leaves
of its bytes, a path the bytes of its UTF-8 text ({citet RFC3629}[]), and
a failure of the file system a result the program receives. The program's
state between requests is a tree, which the host returns unread, so that
the program keeps no function across a request. The protocol's version
is `0`, the pre-release version, which changes with the host as edition
`0` changes with the compiler, and which the first event names. OS inputs
remain explicit in the program's semantics: its arguments are in its first
event and its files in the results of its requests.

The manifest records an edition per program, as Racket's `#lang`, Rust's
editions and Go's `go` directive do. An edition fixes the reader, its
rules of resolution included, and the elaborator. An elaborator is a
committed image and the kernel is fixed, so an old edition's image runs
unchanged. Before the bootstrap completes, sources are converted to the
current edition rather than kept under old ones; editions preserve
meaning across revisions for code relied on beyond the bootstrap. The
present edition is `0`, the pre-release edition, whose rules change with
the compiler and whose sources are converted with them, so that it
preserves nothing across revisions; the first edition is `1`, fixed at the
release. The host reads one edition and rejects a manifest of any other.
Mixing
editions in one program needs an interface between the environments of
elaborators, such as declarations of constructors; that is its cost.

A development record pins the elaborator as well as keeping the source
and its profile. The Pair and Roundtrip records keep the elaborated
definitions that `geb-defs` writes. Regenerating or comparing them
detects a change of expansion or name resolution, as comparing
`bootstrap/compiler.img` does for the compiler. The datatype encoding
is specified in {ref "datatype-completion"}[The datatype language's completion].
A separate Lean specification of expansion can follow.

### Modules
%%%
tag := "modules"
%%%

A module is a block form, `(module M header… body…)` (the decision on
modules). It does not depend on files, so the same source can be kept in
files, in a database or in a content-addressed store, and membership in a
module is structural: a module is a subtree of the document, and a
definition's module travels with it. Blocks nest, each level indenting
its contents by two columns under the layout policy, so the depth of
nesting shows at a glance.

The header is a telescope followed by an export list. Its entries,
`(parameter …)` and `(import …)`, stand in the order of their dependence,
each in scope for the entries after it and for the body: a parameter's
type may use an imported name, and an import may take a parameter as an
argument. A parameter is a sort, an operation, a certificate of a
proposition, or a named telescope, which abbreviates its entries:
declared as `(interface I entries…)`, parameter and import entries under
a name, and taken as `(parameter (m I))`, its entries then named `m.x`.
A certificate is taken as `(parameter (h P))`, `P` a statement
({ref "proposition-parameters"}[Propositions as module parameters]).
An import names a module and supplies every one of its parameters; a
module leaving one of them open declares a parameter of its own and
passes it through. `(import M)` brings `M`'s exports into scope
unqualified, and a clash between two names in scope is rejected;
`(import M as N)` brings them in qualified alone, as `N.x`, which two
instances of one module in one block need. The export list, `(export …)`,
follows the telescope and may name imported definitions as well as the
body's, re-exporting them. A module refers to nothing outside it except
through its imports, its parameters and the blocks enclosing it, so its
meaning is its text and the identities of its imports. An import names a
module by its path from the root; `.` separates the components of a
qualified name, being a token character of {citet RFC9804}[] and already
used so (`Label.app`, `Prim.add`, `Rule.hyp`). `module`, `parameter`,
`import`, `export` and `interface` are keywords no definition may shadow.
In the present syntax of definitions:

```
(module Sorting
  (import Prelude)             ; List, Bool
  (parameter A)
  (parameter (le (A A) Bool))  ; typed by the import above
  (import (Orders A le))       ; both parameters passed through
  (export sort)
  (defn sort ((xs (List A))) (List A) …))
```

A block without an export list exports nothing: a test's ad hoc
definitions, for instance, stay unreachable from other code. The
resolver rejects an entry naming nothing. A module is not reopened: a
second block of one module would either see the first's unexported
definitions or divide its interface, and a module extending another
imports it.

Every definition in a module takes all of its parameters, as in Agda's
parameterized modules ({ref "source-tools"}[Source and its tools]): the
body is one structure over the context the parameters form, abstracted
over all of them as a whole, and an import instantiates the whole of it
at once. A definition that takes fewer belongs in an enclosing block. A
nested module's context extends the enclosing one by its own parameters:
the rest of the enclosing body refers to the exports of a nested module
without parameters of its own by qualified name, `N.x`, and a nested
module with parameters is used through an import in a later module's
header, supplying parameters being an import's work. Declarations keep
parameters of their own, supplied where they are used: a module uses a
declaration at several arguments, as `bootstrap/free-topos/partial-horn.geb`
writes `(List PT)` beside `(nil T)`, and a nested datatype such as
`(data Tree (node T (List Tree)))` applies `List` to the type being
defined, which no header can name.

For parameters that are terms or certificates, the body lies in the
slice over the context `Γ` the parameters form, a telescope denoting one
object: an iterated dependent pair, a certificate contributing a subset
rather than a component. A definition in the body is a morphism in the
context, corresponding to a morphism out of `Γ × X` by functional
completeness {citep LambekScott1986}[]; an import at arguments
`σ : Δ → Γ` is reindexing along `σ`, which on the syntax is
substitution; and imports passing parameters through compose as their
substitutions do. In a topos a slice is again a topos and reindexing is a
logical functor {citep MacLaneMoerdijk1992}[], so the language of a
module's body is the whole language, and a theorem proved in a module
holds at every instance. A sort parameter extends the language instead,
and its instantiation is the logical functor of the datatype language's
completion ({ref "datatype-completion"}[The datatype language's
completion]). A named telescope therefore adds nothing to the semantics.
An import supplying a certificate discharges an assumption as an
interpretation of an Isabelle locale does ({ref "source-tools"}[Source
and its tools]).

Parameters make modules a matter of elaboration: the elaborator
abstracts each module's definitions over its parameters and instantiates
an import by substitution, type parameters being instantiated at
elaboration, and the correctness of the step is the substitution lemma.
Imports and exports are otherwise a matter of the reader; names are
annotations and bear no identity, so modules migrate mechanically.

The elaboration is a pass of its own, before the expansion of the
datatype language, in the seed's reading of a program
(`Geb/Prototypes/Kernel/Modules.lean`) and in the stage-0 compiler
(`bootstrap/modules.geb`), which agree on the tests of
`GebTests/Prototypes/Kernel/Modules.lean`. It flattens a program's
blocks into declarations under qualified names, renaming every name of a
body to what it denotes; each form of the kernel and of the datatype
language gives its children their roles. Bound names and their occurrences
receive the private prefix `%%`, preserving lexical shadowing while keeping
generated references distinct. Quoted data and hole names keep their spelling.
The pattern markers `&` and `_` bind no names. A qualified name that is
not visible becomes the reserved atom `hole`, which denotes nothing, so a
declaration a module does not export cannot be reached by its qualified
name. A module with parameters is a template elaborated at each import
that supplies all of them: a sort parameter is bound by a type
abbreviation of its argument, and an operation parameter by a definition
of its argument applied to fresh variables of the argument types with its
result bound at the result type, so that the argument's type is checked;
the body is then elaborated under the instance's prefix. Binding a
parameter by a definition is substitution of the argument for it, the
kernel's types being monomorphic. A program without modules or binding
and conditional chains is unchanged, and the stage-0 compiler and the
committed image reproduce themselves.

A named telescope is expanded by the same pass. An interface,
`(interface I entries…)`, is recorded under its path from the root, as a
module is, its own named telescopes expanded, and a parameter
`(parameter (m I))` stands for its entries with each name `x` that a
parameter among them binds written `m.x`, read in the scope of the
module that takes them, as an abbreviation is. An import supplies a
named telescope by a list of its entries' arguments, or by the name `n`
of a named telescope among the importer's own parameters, which supplies
`n.x` for each entry. A telescope denotes the iterated dependent pair of
its entries, so the expansion is the identity on the semantics. A
certificate `(parameter (h P))` emits nothing: at an import its argument
is a name, which `h` is bound to, so that a hypothesis passed through
names the theorem its own import supplied, and the import is recorded as
an instance with its certificates ({ref "proposition-parameters"}[Propositions
as module parameters]). The library's `library/Monoids.geb` takes a monoid as a
named telescope and a certificate of its left unit law, and imports the
module at the lists of trees under concatenation, naming the theorem of
`library/Monoids.proofs.geb` that proves the law there.

The same pass expands sequential bindings and guarded conditionals:

```
(let* ((x A e) (y B f)) body)
(cond (p a) (q b) (else c))
```

The first is `(let x A e (let y B f body))`: each value is in the scope
of the preceding bindings, and the body in the scope of all of them;
a later binding may shadow an earlier one. An empty list of bindings
gives the body. The second is `(if p a (if q b c))`: tests stand in
their written order, and exactly one final `(else c)` is required. That
clause alone gives `c`. Both forms expand only where terms occur,
leaving type expressions, quotations, datums and names of holes in their
own roles. A declaration may take neither keyword. Malformed chains
expand to an empty term, rejected by the reader and by the datatype
typing, even in the scope of a local function named by the keyword.
The expansion in Lean and in Geb agrees on the module tests; the seed
and both compilers check the same bundles as the nested forms. The
typing and datatype expansion read neither form.

The sources under `bootstrap/` are written in the two forms. The
conversion {name}`Geb.Kernel.Document.Doc.chains` of a source document
is the expansion's inverse: a `let` or a `let*` whose body is one of the
two becomes one `let*` of the bindings of both, and a conditional, or
the default of a `cond`, whose last branch is a conditional or a `cond`
becomes one `cond` of the clauses of both. It converts a form where the
elaboration gives it the role of a term, and leaves a single binding and
a single test as they are written. A comment line stays before the
binding or the clause that the form after it becomes.
`geb-fmt --chains` applies the conversion to files and then formats
them, and `scripts/bootstrap.sh check` requires every source to be its
fixed point, so a sequence of bindings or of tests is written in the two
forms alone. That a converted program elaborates to the declarations of
the original is tested on examples of each role
(`GebTests/Prototypes/Kernel/Chains.lean`) and not proved; for the
sources it is the reproduction of the committed images, emitted Lean and
mirrors. A binding between two tests and a test between two bindings
still nest.

Each source under `bootstrap/` is a module named after its file, with an
export list of the definitions other sources and the tests use, and
imports of the modules whose exports it uses, so that a program is still
the concatenation of its sources. The entry points `main` and `mainLean`
stay at the root and refer to the modules qualified, as a test's root
definitions import what they use. A definition's name in the flat
program, and so in the mirrors and the proofs about them, is its name
qualified by its module.

A name carries no prefix that would only keep the flat program's names
apart: the Mitchell–Bénabou language's `var`, `app` and `isTy`, the
derivation's `typeIn` and the tactics' `apps` are named as the kernel's
are, and the translation, which takes the kernel's terms to the
language's, refers to the reader and the checker qualified, as
`Check.isTy`, importing neither. A prefix that distinguishes two names in
one scope stays, as `mNatRec` beside the theory's `natRec` and `phVar`
beside the language's `var`, as does a prefix that names a role, such as
`kw` for keywords and `is` for tests. A list function used at several
element types takes its element type as an argument. For example, the
reader takes the tail of a list of child results with `(Lists.tail RR)`.

A whole module written as one block is one form, so an unbalanced
parenthesis inside it leaves the block unreadable to the compiler.
The navigation host recovers its readable prefix and completed children
for the editor ({ref "editing"}[Editing]). The block's closing
parenthesis ends the line of its last definition, so appending a
definition changes that line too.

#### Propositions as module parameters
%%%
tag := "proposition-parameters"
%%%

A parameter whose argument is a certificate of a proposition follows its
first consumer: a theorem proved once about a module with parameters,
holding at every instance, the certificate its hypothesis. The
statements and scripts of {ref "proof-scripts"}[Proof scripts and
certificates] prove theorems about a compiled program's definitions,
which are already instances, so the step requires three things:

* the translation of a module's body into the metalogic over its
  parameters, a sort parameter an object variable and an operation
  parameter a variable of the context, where the elaboration checks the
  generic form and keeps the instances alone;
* an obligation recorded by the elaboration at each import supplying
  such a parameter, the proposition with the instance, in a form the
  authoring runner reads, which changes
  `bootstrap/modules.geb` and `Geb/Prototypes/Kernel/Modules.lean`
  together and so regenerates the committed images;
* the instantiation of a theorem about a module at each import, by the
  rule of application at the import's arguments, its hypotheses
  discharged by the theorems the import names.

The parameter is written `(parameter (h P))`: `h` names the hypothesis,
and `P` is a statement of the `proofs` document over the entries of the
header before it. The kinds of parameter are told apart by their form: a
sort is an atom; an operation a list of its name, its argument types and
its result type; a certificate a list of its name and a statement, which
is a list; and a named telescope a list of its name and an interface's
name, an atom. An import writes a name at the position of a certificate:
that of a theorem of the development, or that of a hypothesis among the
importer's own parameters, which passes it through.

```
(module Monoid
  (parameter A)
  (parameter (e () A))
  (parameter (op (A A) A))
  (parameter (left-unit (forall ((x A)) (equal (op e x) x))))
  (export concat)
  (defn concat ((xs (List A))) A …))

(import (Monoid (List T) empty append append-empty-left) as Appending)
```

The arguments of an import are then the whole of the substitution
`σ : Δ → Γ` along which it reindexes: a certificate cuts a subobject out
of the context, a morphism into a subobject is a morphism into the
context that factors through it, and the name is the proof that it does.

The elaboration of modules reads no statement. It keeps `P` as a datum,
as it keeps a quotation, and records it with the instance; the host
compiles it as a statement over the datatype language at the end of the
module, in the scope of the module's parameters and definitions, where
the module's elaboration at opaque arguments types it and each instance
holds it under its own name. A version of the `proofs` document that
adds a form therefore changes no compiler and regenerates no image.

Theorems about a module with parameters are kept in the `proofs`
document, in a block `(module M THEOREM…)` named by the module's path,
in which the module's parameters are in scope, a hypothesis under its
name. A source holds no theorem and no script, so the compilers read
neither. A script is a program for one version of the prover and is
versioned by its document, where a source is versioned by its program's
edition. And keeping theorems in a module's source would widen the
grammar of sources, a change that is an embedding and so is available
later, where narrowing the grammar is not
({ref "compatibility-contract"}[The compatibility contract]). A module's
text is then not the whole of its theory, and an export list names no
theorem.

The second of the three is complete. Each import of a module with
parameters records, beside the elaborated forms, its instance: a list of
the instance's name in the flat program, the module's path and, for each
certificate, its name, the name of the theorem the import supplies and
the statement as a datum ({name}`Geb.Kernel.instancesOf`, and the third
component of `Modules.expandModulesTree` in `bootstrap/modules.geb`). A
certificate adds no declaration to a template's generic form,
`(%generic …)` over the declarations `(%sort S)` and `(%postulate P A)`,
which `bootstrap/stage1/typing.geb` and `bootstrap/stage1/datatype.geb`
read, so the sources of the program whose typing's soundness is proved
are unchanged.

During the bootstrap a theorem about a module is proved at each of its
instances, which the bootstrap requires and which is complete
({ref "module-theorems"}[Theorems about a module]). The host gives the
authoring runner the instances the program writes, and compiles the
statements of a block's theorems and of the module's certificates at the
end of the module, so that each instance holds its own definition of
each, its parameters and definitions the instance's names in the flat
program. In the block's place the runner states, at each instance, the
obligation of each certificate, proved by the instance of the theorem the
import names at the statement's variables, the two having the same
normal forms, and then each theorem of the block, its
script run there with the names of the block's certificates and theorems
and the instance's definitions qualified by the instance's name. Each
instance's theorem is then a theorem about a compiled program's
definitions, checked as every other is, so that no translation over the
parameters is needed. The cost is a proof at each instance where the
first and third items above prove once. A certificate whose module no
document states a block for is named and not checked. The library's
`library/Monoids.proofs.geb` checks the certificate of its import of
`Monoids.Fold` and proves there that the unit before a list leaves its
product unchanged.

The first and third items follow the bootstrap, where they replace the
proof at each instance by one proof and a step of application at each
import: the theorem is proved once in the slice over the parameters'
context, and reindexing along an import's arguments is the logical
functor that carries it to the instance. Their first version covers
operation parameters and certificates. A
theorem about a module is instantiated at an import with each sort
argument read as its erasure, a type of the kernel in which a datatype
is the trees, as the soundness of the typing relates an opaque sort
({ref "datatype-completion"}[The datatype language's completion]). A
certificate supplied at a datatype is therefore a statement about every
tree. An instance whose certificate holds of the datatype's members
alone requires the sort's instantiation at the datatype itself, which
follows the bootstrap, where type parameters become parameters over
internal universes.

#### Polymorphic definitions
%%%
tag := "polymorphic-definitions"
%%%

State: complete, in the form whose uses write their type arguments.

The library and the bootstrap both use polymorphic definitions. The stage-1 typing
uses `Seq` at `Tx` and `Ty` in the same scope. Two uses of `(Option.Maybe A)` at
the same type denote the same datatype across modules. The combinator prover
supplies both the intermediate type and the result type to `Comp.bind` at each use
({ref "improvements"}[Improvements]).

A definition with type parameters of its own is used at several types in
one scope, its type arguments supplied where it is used, as those of the
kernel's constants are in `(nil A)` and `(foldr A B …)`. A datatype's
declaration takes type parameters likewise, and its instances at equal
arguments are one type wherever they are written, as `(List A)` is. The
requirements:

* A type parameter is a sort, as a module's is. The definition is
  checked once at opaque sorts, as a template is
  ({ref "datatype-completion"}[The datatype language's completion]), so
  that a definition inspecting the trees of its parameter is rejected
  though nothing uses it.
* Instantiation is elaboration (the decision on layers). A use at given
  arguments denotes an instance, a definition of the kernel at
  monomorphic types, and uses at equal arguments denote one instance. A
  definition is passed as an argument at an instance, so no term has a
  quantified type, and the kernel, its checker and the image format are
  unchanged.
* A definition in a module with parameters takes the module's and then
  its own.

Two forms meet these, which differ in where the type arguments come
from. Where each use writes them, the elaboration of modules
instantiates a definition as it instantiates a template at an import,
before the typing, and `bootstrap/stage1/typing.geb` and
`bootstrap/stage1/datatype.geb`, sources of the program whose typing's
soundness is proved, read the forms they read before. Where the typing
infers them, the typing instantiates, which changes those sources and
what the soundness states. The version constructed writes the arguments,
as the kernel's forms do. Inference widens the sources admitted, a
source with its arguments written remaining one, so it is available
later ({ref "compatibility-contract"}[The compatibility contract]), and
follows if the library's writing shows the need.

A definition, a function and a datatype write their type parameters
after their name, and a use writes a type for each after the name:

```
(data (Option A) (none) (some A))
(defn (orElse A) ((d A) (m (Option A))) A
  (case m ((some A x) x) ((none A) d)))
(def (empty A) (nil A))

(orElse T 0 (some T 7))
```

In a term the types that follow the name are its type arguments, and the
terms after them the arguments of the instance: `(orElse T 0 m)` applies
the instance to two terms, and `(empty T)` is the instance itself, the
form in which a definition is passed as an argument. In a type every
element after the name is a type argument, `(Option T)`. In a pattern a
constructor's type arguments precede its variables, `(some A x)`. A name
declared with type parameters is followed by a type for each of them
wherever it is written: alone, or followed by fewer, or in a type by
more, it is rejected. A type abbreviation takes none in this version: an
instance is named from its arguments with their abbreviations expanded,
as follows, and the abbreviation an instance of such a declaration would
be is not declared until after the names in the form that uses it are
written.

Module elaboration instantiates, in the stage-0 compiler
(`bootstrap/modules.geb`) and in the seed's reading
({name}`Geb.Kernel.elabDecl`, {name}`Geb.Kernel.instanceOf`), which agree
on the tests of `GebTests/Prototypes/Kernel/Modules.lean`. A use denotes
an instance: the declaration with each parameter bound by a type
abbreviation of its argument, as a template's sort parameter is bound at
an import, elaborated in the scope of the declaration and written into
the flat program before the declaration that first uses it. An
instance's name is the S-expression of its use, `(Optional.orElse T)`,
in the names of the flat program and with the type abbreviations of its
arguments expanded ({name}`Geb.Kernel.instName`): an atom that is a
token of {citet RFC9804}[] is spelled as it is and any other verbatim,
by its length, so that distinct uses have distinct names whatever
characters their atoms hold. A parameter's abbreviation is named after
the instance, `(Optional.orElse T).A`, and a datatype's constructors by
their own uses, `(Optional.some T)`. Uses at equal arguments therefore
denote one instance, in whatever modules they are written and whether an
argument is written as a type or as an abbreviation of it: a function of
one module returns `(Option T)` and a function of another takes it, with
no export of an instance. A datatype's use of itself at its parameters,
in its own declaration, denotes the instance being declared; a datatype
whose declaration applies it to other types has no finite set of
instances, and is rejected. The renaming of a declaration's body has no
state, so it writes a use as a node no reader writes, and the uses are
named, and the instances not yet written elaborated, where the renamed
form is emitted ({name}`Geb.Kernel.emitForm`); an instance is one level
of the tower that bounds the nesting of modules, whose height counts the
declarations with type parameters as well.

Where it is declared, a declaration with type parameters is elaborated
once at opaque arguments, a sort `(%sort S)` for each parameter: into a
form `(%generic …)`, as a template is, or, where a template declares it,
among the forms of the template's own instance at opaque arguments, in
which the template's parameters are opaque as well. The stage-1 compiler
checks it there and every compiler then drops it, so a declaration
inspecting the trees of its parameter is rejected though nothing uses
it. A declaration in a module with parameters takes the module's and
then its own: it is declared in each instance of the module, in the
scope of that instance's parameters.

An instance of a datatype is a datatype of the datatype language, whose
fields hold trees, the values of datatypes and those of sorts
({ref "datatype-completion"}[The datatype language's completion]). A
datatype with a field of a parameter's type is therefore instantiated at
the trees and at datatypes, and its instance at a type of lists, of
pairs or of functions is rejected where it is used, as a template's is
at its import. The check at opaque arguments admits the declaration, a
sort being represented as the trees are, and says nothing of the types
an instance may take; a function or a definition, which declares no
field, is instantiated at every type.

A failure of the check at opaque arguments is reported at the subterm of
the declaration that does not check, its types as the declaration writes
them: for `(defn (peek A) ((x A)) T (label x))` the diagnostic selects
`x` and names `T` and `A`. An instance that does not check at types a
source writes, a use at a term where a type stands or a datatype's at a
type its fields do not hold, is reported at the declaration that writes
the use, with the use
(`GebHost/Compiler.lean`, `GebHost/DatatypeTyping.lean`,
`scripts/tests/test-geb-compile.sh`). In the editor an occurrence of a
name declared with type parameters resolves to its declaration, in a
term, a type and a pattern, and an occurrence of a type parameter to its
binding (`GebHost/Navigation.lean`, `scripts/tests/test-navigation.sh`).

An instance is a definition its program compiles, as a template's is at
each import, so instances add to a program's compile time
({ref "improvements"}[Improvements]). Since uses at equal arguments
denote one instance, a program compiles an instance for each distinct
list of arguments, not for each use. A program that declares no name
with type parameters has each of its forms emitted as it is, with no
pass over it for its uses.

The acceptance is that of {ref "authoring-sequence"}[The sequence and
its acceptance], met by the program of `examples/polymorphic/`
({ref "downstream-authoring"}[A Geb library and its downstream
application], step 4), and by the stage-1 compiler's agreement with the
stage-0 compiler on such programs and its rejection of those that
inspect a parameter (`GebTests/Prototypes/Stage1.lean`); the stage-0
compiler and the committed image reproduce themselves
(`scripts/bootstrap.sh check`). The library's modules are written in
these forms from the first. The bootstrap sources now use them as well
(the decision on conversion). The name of an emitted instance includes its
type arguments, and the first use determines its position. The agreement proofs
and the soundness developments refer to those instances in the regenerated mirrors
and program images ({ref "downstream-authoring"}[A Geb library and its
downstream application], step 12).

### Documentation
%%%
tag := "documentation"
%%%

The markup of comments is Verso's (the decision on documentation). Its
storage is fixed before substantial prose is written, and rendering
follows once storage round-trips. A reference such as
``{name}`infer_subst` `` cannot be inferred mechanically from prose that
reads "the substitution theorem". A migration keeps unmarked prose byte
for byte but cannot tell which words were meant as references, so
references that should follow renaming are marked from the start. The
roles are the four the repository's Lean modules use, `{name}` resolving
Lean constants as it does there, and one more, `{geb}`, for Geb
definitions, resolved against the declarations of the manifest's
program, so that a comment citing both a Geb definition and the Lean
theorem about it is unambiguous; both are checked with the sources.
Verso's design suits this use: its markup fails
on mismatched or unmatched delimiters rather than guessing, parses with
little lookahead, and extends by roles and directives rather than
textual sub-formats (Verso's user guide, § Design Principles). Verso's
markup is defined by its implementation in Lean rather than by an
independent specification, so a field of format and version with the
prose's bytes records the subset in use, and permits starting from that
subset without a complete parser; `scripts/extract-pr.sh` converts the
four roles to Markdown where Markdown is wanted. The convention the
sources follow is kept: a block of comments immediately before a form
documents it, and a block followed by an empty line is prose.

The subset is version `0` of the format `verso` that a document's profile
names ({name}`Geb.Kernel.Markup.parseProse`). A block of comment lines,
the lines between two empty lines of the source, is one text, of
paragraphs and code blocks, whose lines hold text, escapes, code, and code
under the four roles; any other construct of Verso's, and a character
that would begin one, is rejected rather than read as text. Verso's parser
in Lean's core reads every text the subset admits to the same blocks
({name}`Geb.Kernel.Markup.versoBlocks`), which the tests check at their
examples and the check of the sources at every comment. A reference by
`{geb}` resolves as a name resolves in Lean's namespaces: inside the
modules `M₁ … Mₖ`, `x` refers to the first of `M₁.….Mₖ.x`, …, `M₁.x` and
`x` that the sources of the program declare, and a note's links resolve
alike from the declaration they document; `{name}` resolves to a
constant of the `Geb` library, and `{cite}` to an entry of
`docs/references.bib`. The executable `geb-doc --check`, which
`scripts/bootstrap.sh check` runs over every manifest, rejects prose
outside the subset and a reference that resolves to nothing, naming the
file and the declaration the comment stands before
({name}`Geb.Kernel.Markup.check`).

{ref "first-authoring"}[Writing a first Geb development] includes
the Pair development with `gebProgram` from `manual/GebManual/Geb.lean`.
The manual renders its source and prose, checks examples and references,
and replays the certificate. {ref "library"}[The Geb library] includes
the shared library a source to a section, each a page of its own, with
`gebSource`, which compiles the program and checks its examples, prose
and references, and the library's proof document with `gebProofs`, which
proves its theorems as the chapter builds, the library keeping no
certificate. A declaration is a link target of the manual's, named by its
program and its qualified name, so that a reference to it resolves from
another page and the declarations of two programs that name one module
stay apart.

The alternative, docstrings in the emitted Lean, would render Geb's
prose beside the Lean denotations, generated artifacts, rather than the
source, and would change the backend `bootstrap/stage1/lean.geb` and its
committed artifacts. What it alone offers, documentation on hover where
a Lean proof cites an emitted definition and the emitted definitions in
doc-gen4's reference, remains available as a further renderer of the
same document: docstrings pointing to the page, generated with Lean's
comment delimiters, quoted identifiers and markup escaped explicitly,
since a string interpolated into generated Lean is not a safe encoding of
a document.

The model of documentation stays independent of its renderer, which
permits either view and renderers without Lean. Files whose comments come
first and literate Markdown whose prose comes first are two printers of
one document type, so either can be adopted later mechanically. The
acceptance is a module with a description, a documented definition, a
checked example and a cross-reference; editing only its documentation
changes the rendered manual and the document's identity and leaves the
checked core's identity unchanged.

### Editing
%%%
tag := "editing"
%%%

Paredit and parinfer, the two models of editing balanced text that the
survey describes ({ref "source-tools"}[Source and its tools]), bear on
neither the document type, the reader nor the formatter. Paredit's
commands keep parentheses balanced by construction, whatever the layout,
`geb-fmt` restoring the layout after them. Either serves the same Geb
source: the authoring profile uses no brackets or braces, whose display
hints and transport encoding are never written by hand, and its strings
are those parinfer reads, delimited by double quotes with backslash
escapes; the formatter's output is a fixed point of both of parinfer's
modes.

The editor registers a `geb` language through an extension manifest, a
language configuration and a TextMate grammar, with
Mike's Paredit configured for it as the structural editor (the decision on
the editor); Mike's Paredit having few installations, its version is
pinned and tested. Parinfer is optional: its extensions fix their
languages and are unmaintained, so it enters, if wanted, through the
`geb` extension calling the `parinfer` library's `parenMode` or
`smartMode` on formatted files. `geb-fmt` is the formatter; a test in
continuous integration,
`parenMode(x).text === x && indentMode(x).text === x` at a pinned
parinfer, keeps its output usable under parinfer.

Before an extension is the supported default, it passes a fixture of the
profile: nested bindings, parentheses in comments, parentheses and
semicolons in quoted atoms, escaped quotes, Unicode names, input with
CRLF, and incomplete syntax. Navigation, selection, wrap, slurp, barf and
undo are tested in VS Code; formatting is tested by comparing the parsed
documents, annotations included, before and after, and structural edits
by their intended change of the tree with the checker run again. An
editor's recognition of other brackets or reader macros never defines
Geb syntax. The Geb extension supplies Format Document and disables
formatting on save by default.

The extension is in `editors/vscode/`, and contributes a task for
formatting a saved file. Its commands select a
program by its manifest in workspace settings and invoke the host's
compilation, its running of an entry on a file and with requests
({ref "files-editions"}[Files, editions and the host boundary]), proof
search, certificate replay, kernel-hole reporting and development
preservation. The selection is remembered, source and imported
proof buffers are saved before commands reading the current program, and
results are displayed in task terminals. Compilation, proving and
replay also publish located diagnostics in the Problems view. The preservation
commands retain a saved proof without search and keep records immutable. The command fixture
exercises the host tools from a separate workspace folder, including
imported proofs, located errors, failed proofs and open holes. Its grammar,
bracket matching and formatter task are tested in VS Code. Mike's Paredit 0.2.1
fails navigation across a quoted semicolon and navigation in CRLF input,
so the structural editor is built from its upstream commit with a patch
(`editors/vscode/patches/`), under a version, `0.2.1+geb.1`, of the
release's precedence, so that VS Code's updates do not replace it by the
release. The build passes the structural fixture in continuous
integration, and the release's failures remain reproducible beside it.
The extension's README describes the tests and installation.

The extension also supplies declaration navigation, documentation on hover,
the outline of a file and symbol lookup across the selected program.
`geb-author navigation` reads snapshots of open buffers, uses the document
lexer for occurrences and the module elaborator and its binder-aware
renamer for references, and returns source declarations. Imports and aliases
resolve as in compilation; an instantiated declaration opens its template.
Comments preceding a declaration or its note supply its hover text.
Navigation saves no buffer and compiles no program. The extension translates
the host's byte positions into editor positions and discards results after
an input buffer changes. Local references navigate to their binders, including
sequential bindings and pattern branches. The entry proof document and its
imports supply theorem outlines, statement and script hover, and navigation
among earlier theorems, quantified variables, hypotheses and script binders.
Completion follows these scopes and the elaborator's visible import spellings;
it quotes names as the authoring profile requires. Type positions offer type
names. Comments, quoted data and hole identities supply no completions.

During incomplete edits, the host recovers readable prefixes and completed
children of open forms. Outlines may also show missing entries from a previous
successful parse, labelled as such; definition, hover and completion use only
current locations. Recovery supplies no compiler input. Strict-encoded sources
have no editor navigation interface.

Format Document formats an unsaved buffer through the existing document
formatter, retaining comments and annotations; one undo restores the original
text. Malformed input leaves the buffer unchanged. The Geb Obligations view
checks the selected manifest's source snapshots
with the kernel hole checker or the datatype typing pass. It displays each
obligation's expected type and context and links
to its source occurrences, invalidating the report when an input changes.
A completed check is distinguished from open obligations or rejected input.
Find All References and Rename Symbol follow the same resolution as Go to
Definition. Rename checks the proposed source snapshots for capture.

A tree-sitter grammar for Geb is derived from the same profile when the
editors that use tree-sitter need it, from tree-sitter-scheme as a base,
and its recovery from errors never supplies trusted input to the
compiler. Nothing is needed now.

The executable `geb-compile`
reports what rejects a program as `FILE:LINE:COLUMN: error: MESSAGE`, at
the term of the first failing definition whose type is not the type
expected there, or at that definition's name where no such term is found,
at a hole of a definition, at the
name of the module among whose forms the modules do not elaborate, at an
atom the implementation reserves, or at the character or parenthesis at
which the text does not read. The spans are a derived annotation: after
the compiler has rejected the program, `GebHost/Locate.lean` runs the
document lexer over each source as written beside a count of lines and
columns, and finds the declaration that a name of the flat program
denotes by its path of modules; nothing the compiler checks or writes
holds a span, and the function that finds one is untrusted. `geb-compile
check SOURCE` compiles, and writes nothing, the sources of the nearest
manifest that lists a source, up to that source, or the source alone where
none lists it, a module importing only modules declared before it.
`geb-author check FILE` does so for a source and, for a proof document,
proves it against the program it names by `(program NAME)`, the manifest of
that program name in its directory or the nearest above, and writes
nothing ({ref "internal-statements"}[Statements over the internal
language]); its report reaches an editor through efm-langserver
(`editors/efm-langserver/config.yaml`) or, in VS Code, through the task
`Geb: check saved file` and the problem matcher the `geb` extension
contributes. For kernel program prefixes, {name}`GebHost.Typing.check`
reports the failing vertex and an expected type, delegating typing
decisions to the compiled checker. The separate, untrusted pass maps that
vertex through the source correspondence to the original expression,
including under binders, `let`, `defn` and modules. For a program with
datatype declarations, `GebHost/DatatypeTyping.lean` follows the form the
expansion writes for the definition the typing rejects, each node's type
the compiled typing's, and reports the subterm whose type is not the one
its form requires, with the two types before their erasure, and each
hole with the type required of it and the variables bound around it. A
second untrusted pass maps the vertex to the source through the forms
module elaboration and the expansion write for the source's.
The obligations view displays those obligations at their source occurrences.
The VS Code client reuses the navigation index, tracks buffer versions,
discards cancelled results and translates byte positions. A Language
Server Protocol client would need an adapter for its negotiated position
encoding.

### Typed holes
%%%
tag := "typed-holes"
%%%

The first step is implemented. `Geb/Prototypes/Kernel/Hole.lean` treats a
sketch with one hole of type `A` in context `Γ` as a kernel term in
`A :: Γ`, the innermost free variable standing for the hole, its
occurrences under binders included, and a filling as a term of type `A`
in `Γ`:

```
sketch : A :: Γ ⊢ B
filling : Γ ⊢ A
subst filling sketch : Γ ⊢ B
```

In the cartesian interpretation the sketch is a map `A × Γ → B`, the
filling a map `Γ → A`, and filling composes the sketch with
`⟨filling, id⟩ : Γ → A × Γ`: ordinary substitution, whose denotation is
the kernel's {name}`Geb.Kernel.infer_subst`. {name}`Geb.Kernel.fillHole`
checks the expected type, the filling and the sketch before
substituting; {name}`Geb.Kernel.infer_fillHole` gives the type and
denotation of every accepted result, and
{name}`Geb.Kernel.fillHole_of_infer` accepts every valid input. The
examples of `GebTests/Prototypes/Kernel.lean` cover capture avoidance,
repeated occurrences, and rejection of wrong types, variables escaping
their scope, invalid sketches and malformed expected types. No slice or
presheaf construction is needed for this operation. The hole is the case
of one hole of the lambda-lifting the survey describes
({ref "holes-and-search"}[Holes and search]); the literature there is a
reference for the interface, and its calculi need not enter Geb's
trusted logic.

Holes in programs, the next layer:

* Holes are forms `(hole name)`, written `?name` in the authoring profile
  ({ref "rfc9804-syntaxes"}[The syntaxes of RFC 9804]). The reader takes
  them as variables of the free monad of the definition, the directions
  of `docs/definitions.md`, so that filling is linking, the Kleisli
  composition the definitions prototype proves associative
  ({name}`Geb.Definition.link_assoc`).
* Each hole has an identity, a declaring context, an expected type and
  its occurrences in the source; repeated uses of a named hole share one
  obligation, and unrelated holes of one type do not. Uses in contexts
  other than the declaring one carry explicit substitutions from it, the
  closures of {citet NanevskiPfenningPientka2008}[].
* Expected types come from bidirectional checking, with first-order
  unification of simple types, which is decidable; people fill holes, so
  no higher-order unification arises. An initial implementation may
  require explicit types and decline to evaluate through holes; inference
  of missing types and live evaluation are extensions.
* Each hole is reported with its context, the names of its binders taken
  from the document, and its type. The trusted checker is unchanged: a
  program with holes checks exactly when its lambda-lifting does.
* A slice `Set/(Ctx × Ty)` is the bookkeeping; presheaves on contexts are
  needed only for metasubstitution capturing ambient variables or for
  first-class contextual types, neither of which is wanted.

Holes in proofs: a leaf `hole` carries an open sequent
`Γ_h | Φ_h ⊢ ψ_h`; the checker returns the conclusion with the list of
open obligations and certifies `(⋀_h ∀Γ_h. (⋀Φ_h ⇒ ψ_h)) ⊢ goal`, sound
in every topos since it uses intuitionistic `∀` and `⇒` alone. Filling is
grafting, the bind of the free monad of derivation trees. Only a closed
derivation is accepted as the original theorem; a sketch is state of the
editor, not an axiom or a completed program.

Only a term with all its holes filled, or a derivation with all its
obligations discharged, is accepted as the completed program or theorem.
Search may propose fillings ({ref "search-synthesis"}[Search and
synthesis]); the checker checks their types and the certificates of any
claimed properties. The checker of holes is the second stronger checker
the bootstrap requires (the decision on stronger checkers), admitted
beside the first, the checker with a step of conversion, rather than
beside the base checker: its certificates are the conversion checker's
with leaves for holes, its translation targets the conversion checker,
and soundness chains from holes to conversion to the base, as Milawa's
levels layer ({ref "the-next-phase"}[The next phase]). Its conclusions
are conditional, the obligations of the holes implying the goal, which
the base checker can state, so admission applies to it as to any
checker. Admitting a checker of open sketches is not admitting their
unresolved conclusions, and an unresolved hole never becomes an axiom.
It rests on the metalogic's prover in Geb, which is complete.

The Lean checker is {name}`Geb.FreeTopos.Internal.ProofHoles.check`
(`Geb/Prototypes/FreeTopos/Internal/Holes.lean`). Its sketches are the
free monad of conversion rules, with a full sequent declared for each
hole identity. An occurrence must match that sequent exactly, including
its object parameters, context and hypotheses; holes suspend proofs of
formulas, not rewritings. The report retains occurrences in premise
order, repeated identities sharing their declaration.
{name}`Geb.FreeTopos.Internal.ProofHoles.valid_of_checks` proves
conditional validity in Lean, assuming each reported sequent valid in
its own context. {name}`Geb.FreeTopos.Internal.ProofHoles.fill` checks
the fillings against those sequents and rechecks their grafting, which
may introduce further holes. Finishing requires no holes and returns an
ordinary conversion certificate, proved accepted by
{name}`Geb.FreeTopos.Internal.ProofHoles.convChecks_of_finish`.
`GebTests/Prototypes/FreeTopos/InternalHoles.lean` tests contexts under
extensionality, cut and induction, repeated identities, filling in stages,
and rejection of wrong sequents and unfinished proofs.

{name}`Geb.FreeTopos.Internal.ProofHoles.Closed.certify`
(`Geb/Prototypes/FreeTopos/Internal/Holes/Closed.lean`) translates open
sketches to ordinary conversion certificates of
{name}`Geb.FreeTopos.Internal.ProofHoles.Closed.conditional`. Each
obligation's hypotheses imply its conclusion, universally quantified
over its context. The hole conditions imply the same closure of the
original sequent, so the resulting theorem has neither hypotheses nor
free term variables; object parameters remain external. The logical
definitions and theorems are those of {name}`Geb.FreeTopos.Internal.Logic.defs`
and {name}`Geb.FreeTopos.Internal.Logic.theorems`, at the supplied offsets.
The translation checks both its input and its output in the original
environment. {name}`Geb.FreeTopos.Internal.ProofHoles.Closed.valid_of_certify`
proves the conditional theorem valid without assuming the holes valid.

The translation proves closed lemmas in premise order and combines them
by cuts. Rose-tree uniqueness is derived from induction with its
hypothesis, using list induction to pass from a list of true equations
to equality of lists of values. Embedded sequent certificates are
restricted along the inclusion of the truth subobject of the added
hypotheses; their intermediate equations remain local cuts. Neither
construction adds a theorem to the environment. Construction and replay
can fail, and successful translation of every accepted sketch is not
claimed. The direct translation
{name}`Geb.FreeTopos.Internal.ProofHoles.certify` keeps the original term
context, but cannot carry hole conditions into a rose-tree uniqueness
premise or adapt an embedded sequent certificate.

`GebTests/Prototypes/FreeTopos/InternalHolesConditional.lean`,
`GebTests/Prototypes/FreeTopos/InternalHolesClosed.lean` and
`GebTests/Prototypes/FreeTopos/InternalHolesSequent.lean` test conditional
certificates under binders, cut and induction, hypothesis references in
conversion steps, repeated holes, open rose-tree uniqueness and sequent
transport. In `bootstrap/metalogic.manifest`, the `ProofHoles` layer
exposes `ProofHoles.checkSketch`, `ProofHoles.fill` and `ProofHoles.finish`.
A hole is a node of label 42 over its identity. Rule nodes retain the
conversion certificate encoding. `HoleConditions.conditional` computes
the closed theorem, and `HoleCertificates.certify` checks the sketch,
constructs a certificate, and replays it at that theorem in the original
environment. `GebTests/Prototypes/FreeTopos/Agreement/ProofHoles.lean`
proves agreement on acceptance, the occurrence report and the closed theorem
for encoded sketches with serializable conversion rules. It also proves
that every certificate the Geb translator returns passes the Geb conversion
checker. `proofHoles_agree` in `GebTests/Prototypes/FreeTopos/Agreement.lean`
connects both results to the globals loaded from the manifest.
`GebTests/Prototypes/FreeTopos/ProofHolesMirror.lean` exercises the emitted
checker and the certificates it returns.

The authoring interface is that of
{ref "proof-holes"}[Holes and goals]: a hole of a proof script is a tactic
of the prover written in Geb, whose derivation of the script holds, where
the hole's tactic is run, a leaf of no rule that keeps the sequent the
tactic is given, and the runner reports those leaves, with the sequents of
the steps that fail in a script that proves nothing, and writes no
certificate. To certify a conclusion under the sequents of its holes,
the metalogic checker takes a sketch and its declarations.

The checker of holes in programs is written in Lean, in the suspending
form (`Geb/Prototypes/Kernel/Holes.lean`). A checker written as
Canonical-min's is, suspending at unassigned metavariables, reports each
hole's goal as the constraints suspended on it, so the report of holes and
the search that fills them share one implementation
({ref "search-synthesis"}[Search and synthesis]). Canonical-min keeps
suspended work as closures of Lean in a continuation monad, through
`partial` functions; the repository's rules admit no function calling
itself, so the checker keeps it as explicit finite work items. The
kernel's types are simple, so the type at a hole's position does not
depend on the term that fills it, and every check a hole suspends is an
equation between types: the work items are the equations of the program's
typing, the comparisons of {name}`Geb.Kernel.infer` with a metavariable
for each type the kernel's terms do not annotate, and unification, a step
function iterated within a natural-number budget, resumes each as the
metavariables it mentions are assigned ({name}`Geb.RoseTree.unifyFrom`),
definition by definition, so that an ill-typed program is rejected at the
definition that fails. A hole's goal is its metavariable under the
unifier.

The checker lifts each hole out of the program: an occurrence becomes the
application of a variable bound around the definitions to the names of the
hole's context, the outermost first, so that the kernel's resolution reads
every definition and an occurrence elsewhere than the declaring one
substitutes by name. Filling a hole is substitution for its variable,
extending {name}`Geb.Kernel.fillHole` from one hole to many
({name}`Geb.Kernel.Holes.infer_fillAt`), and the filling's closure over the
hole's context captures no variable of the term it fills
({name}`Geb.Kernel.Holes.infer_fillAt_closed`). The checker leaves
{name}`Geb.Kernel.infer`, the trusted checker, unchanged: a program is
accepted only when its completion, each hole replaced by the closure of a
term of its expected type, loads ({name}`Geb.Kernel.Holes.load_completion`),
so a program with holes is accepted only when its lambda-lifting checks at
some types of its holes. That every such program is accepted, the
completeness of the unification, is tested and not proved. The command
`geb-kernel holes` displays each hole's context and expected type, and
reports a program without holes as complete. The checker is a tool of the
Lean host, as the report of the datatype language's holes is, and nothing
the bootstrap trusts reads its result. Fillings with holes of their own
and the steps the refinement search takes follow the bootstrap with the
Geb-native refinement search ({ref "search-synthesis"}[Search and
synthesis]), and with them the transcription of the checker into Geb,
proved in Lean to agree by the method of the metalogic's checker.

### Search and synthesis
%%%
tag := "search-synthesis"
%%%

The obligation of a hole is the interface to synthesis. A request
carries the frozen dependencies, the profile, the context, the target
type or proposition, the permitted grammar, examples and a budget of
resources; a result carries a candidate and, when a semantic property is
claimed, its certificate, with the revision of its input, so that it is
not applied silently to another hole. Failure or exhaustion of the budget
refutes nothing. The interface of a machine
({ref "choice-of-machine"}[The choice of machine]) is this one at its
most general: the target is a type, and the result an inhabitant that
the checker checks.

`geb-author suggest MANIFEST BUDGET [DEPTH [PROOFS]]` tries up to `BUDGET` distinct complete
assignments to named holes in datatype source. A filling is a visible variable, a visible
datatype constructor with its fields, or a function applied to one or more arguments. The
function may be bound locally or be a visible definition. For a generic function, matching the
result to the target fixes the type parameters it mentions. For parameters occurring only in the
supplied arguments, the search tries types occurring in the target or the local binders' types.
When an argument can itself be a call, the search also uses result types of local and
monomorphic functions and types occurring in visible datatype instances. A parameter absent from
the signature takes `T`. Each term argument has the required type before erasure.
A variadic field takes a list. The default
maximum depth is two. Variables have depth zero. A constructor or function call adds one
level, regardless of its arity. Deeper assignments follow the shallow ones.
Each named hole has one source spelling across
its occurrences. Each trial compiles the filled program and evaluates all examples in the
manifest's sources. In a copy of `library/Optional.geb`, replacing the two
bodies of `Optional.orElse` by `?present` and `?absent` gives `x` in the `some` branch and
`d` in the `none` branch. Returning `d` in both branches fails the example for `some 7`.
For `Lists.nth` the two branch results both have type `(Option A)`. The existing examples
select `(none A)` for an empty list and `(some A x)` where the branch binds its head `x`.
In the body of `Lists.map`, the head `x` has type `A` and `f` has type `(Arrow A B)`.
Replacing `(f x)` with `?mapped` leaves a hole of type `B`. At depth one the search recovers
`(f x)` and checks the example mapping seven and eight to eight and nine.
In the downstream client's `Upgrade.after`, the example for `Upgrade.migrate` selects
`(contents xs)`, an application of the imported library function `Requests.contents`.
In `Client.mirror`, a hole in place of `(reverse T xs)` has type `(List T)`.
The result type of `Lists.reverse` determines the type argument `T`, and the example for
`Client.run` checks that the input bytes are followed by those bytes in reverse order.

The JSON result gives the number of assignments tried and a revision of the input files.
`found` gives the suggested source edits, with one-based inclusive byte ranges and replacement
text including any needed separators. `complete` reports a program that already checks with
its examples. `no-match`
exhausts the choices within the specified depth and `budget` leaves choices untried. A hole needs a
declared or inferred target type for this search. The command leaves each input on disk
as written.

With a proof document `PROOFS`, the specification of a hole is the theorems of the document's
development whose statements name the definition holding it: an atom of the statement is the
definition's name or the name of one of its instances. Where a hole's definition is named by no
theorem the command fails, since the development then specifies nothing of the hole. A trial
whose examples pass proves the development about the filled program with the prover written in
Geb, as `geb-author prove` does against the program, and replays its certificate; a filling is
reported only where both succeed. The development is proved whole, so that a theorem of it that
names no hole's definition and is not proved about the filled program withholds every filling.
The result lists the theorems naming the holes' definitions under `theorems`, and its revision
covers the development's documents. In a copy of the library from which every example of
`Optional.orElse` is removed, `?present` and `?absent` in place of its two bodies, the theorems
`or-else-some` and `or-else-none` of `library/Datatypes.proofs.geb` select `x` and `d`.
With `d` in the `some` branch, a filling no example rejects, the search reports `no-match`,
since `or-else-some` is not proved. A development the prover does not prove refutes no
filling: `no-match` reports the fillings tried, not that no filling exists.

The target is explicit. Inhabiting a computational type such as
`Tree → Tree` specifies no behavior, so a program and a derivation of its
specification are searched together, sharing unknowns. A derivation of an
internal existential statement is not an executable witness
({ref "holes-and-search"}[Holes and search]), and a broader claim of
extraction needs its own theorem. For unique existence the repository
proves the property of descriptions
({name}`Geb.FreeTopos.Internal.description`). When a program is
requested, a term of the executable fragment is required.

In order of availability:

1. Lookup of matching local terms, introduction of constructors,
   application, rewriting by named theorems and bounded enumeration, with
   the prover as the producer of certificates: these make explicit typed
   holes useful without a new dependency.
2. A typed enumerator beside the combinator prover of
   `Geb/Prototypes/FreeTopos/Prover.lean`, recursing only through `iter`,
   `fold`, `para` and `foldr`, so that totality is given. The universal
   property of the fold reduces the synthesis of a recursive function
   from examples to that of its non-recursive step; candidates are pruned
   by observational equivalence and by evaluating partial candidates, the
   suspension of the refinement search below supplying the latter. A
   certificate is the kernel term with its examples, checked by typing and
   evaluation, or, against a specification, a derivation from the
   prover's normalization and induction.
3. Search over the prover's choices, with equality saturation whose
   explanations become the prover's certificates of rewriting, and
   refinement in the manner of Canonical for choices of induction, motive
   and lemma.
4. SMT and syntax-guided synthesis for fragments with suitable encodings.
   Z3 already proposes decorations in the elementary-affine prototype,
   `scripts/eal/eal.py`, validated in Geb; cvc5's SyGuS interface also
   restricts candidates by a grammar. An SMT proof is not a Geb proof: its
   theory, Boolean reasoning and encoding must be related to the
   constructive metalogic, and a proof of unsatisfiability of the negated
   goal in a classical encoding yields constructively only a doubly
   negated conclusion. A first integration takes candidates checked by
   Geb's rules, or a fragment with a proved translation of certificates,
   and a report of no solution is never trusted.
5. Shared enumeration in the manner of SupGen. Superposition is a
   representation of search, not a new constructor of the accepted
   language; the decoded result passes Geb's checker whatever found it.
   The fourth stage of the interaction-net arm of
   {ref "choice-of-machine"}[the choice of machine], superpositions for
   searching certificates, is where it would enter, after the bootstrap
   and after typed and
   shared enumeration are compared on one finite grammar and set of
   obligations, measuring generation, checking, size of certificates,
   time and peak memory together.

Constraint pruning and sharing address different costs and may later be
combined. None of these is a prerequisite for preserving source across
revisions of the bootstrap; synthesis produces source and constrains the
format through holes only.

Three properties of Geb fit Canonical ({ref "holes-and-search"}[Holes and
search]).

* A checker of Geb is a fold over a tree of rule applications, that is,
  over the terms of a signature of the Logical Framework: judgements are
  families of types indexed by the terms they relate, and rules are
  constants. An inhabitant of a judgement is, after decoding, a
  certificate for Geb's trusted checker to check again, and a wrong
  encoding costs completeness, never soundness.
* Canonical's metavariables with local contexts are the metavariables of
  contextual modal type theory, and a checker written as Canonical-min's
  is reports each hole's goal as the constraints suspended on it: the
  report of holes and the search that fills them are one program
  ({ref "typed-holes"}[Typed holes]).
* Canonical accepts reduction rules. Given the kernel's computation rules
  (β, projections, the folds at constructors) as rules, an equation that
  holds by computation holds definitionally, and the search is left the
  structural choices of induction, motive and lemma, which complements
  the normalizing prover.

Experiments were made on one machine with Canonical and Canonical-min at
Lean v4.34.0, the goals stated in Lean as Canonical-min's DTTBench states
them, the signature as hypotheses:

:::table +header
*
  * Goal
  * Encoding
  * Canonical
  * Canonical-min
*
  * `foldr cons nil xs = xs`
  * Rules of Gödel's T as axioms
  * Found, about 1 s
  * Not found in 60 s
*
  * Uniqueness of the right fold
  * The same, with symmetry and congruence of an argument
  * Found, about 100 s
  * Not run
*
  * Uniqueness of the right fold
  * Equality by reflexivity and a Leibniz eliminator
  * Not found in 180 s
  * Not run
*
  * Associativity of appending
  * Rules of Gödel's T as axioms
  * Not found in 60 s
  * Not run
*
  * The three theorems above
  * Lean's `List`, the fold's equations as reduction rules
  * All found, 11 s in all
  * Not run
*
  * Length and sum of `List Nat` from three examples each
  * Lean's `List` and `Nat`
  * Not found in 30 s and 60 s
  * Not run
:::

The machine has 16 threads (AMD Ryzen AI 9 HX 370); Canonical used all
of them. Canonical-min was measured at the revision the survey names,
Canonical at revision `9932a00` of CanonicalLean, which its tag `v4.34.0`
named before the release was replaced. To reproduce: the manifest
of Canonical-min pins an untagged revision of CanonicalLean, for which no
release archive exists, so the revision is replaced by the tag's; and the
tactic's native library is loaded when a goal is built as a module of the
package by `lake build`, not by `lake env lean`.

The signature of the rules of Gödel's T over lists, in higher-order
abstract syntax, with nothing computing definitionally, is:

```
(Ty : Type) → (Tm : (A : Ty) → Type) →
(Eq : (A : Ty) → (a : Tm A) → (b : Tm A) → Type) →
(trans : (A : Ty) → (a b c : Tm A) → Eq A a b → Eq A b c → Eq A a c) →
(List : (A : Ty) → Ty) → (nil : (A : Ty) → Tm (List A)) →
(cons : (A : Ty) → Tm A → Tm (List A) → Tm (List A)) →
(congCons : (A : Ty) → (x : Tm A) → (xs ys : Tm (List A)) →
  Eq (List A) xs ys → Eq (List A) (cons A x xs) (cons A x ys)) →
(foldr : (A B : Ty) → Tm B → (Tm A → Tm B → Tm B) → Tm (List A) → Tm B) →
(foldrNil : (A B : Ty) → (z : Tm B) → (s : Tm A → Tm B → Tm B) →
  Eq B (foldr A B z s (nil A)) z) →
(foldrCons : (A B : Ty) → (z : Tm B) → (s : Tm A → Tm B → Tm B) →
  (x : Tm A) → (xs : Tm (List A)) →
  Eq B (foldr A B z s (cons A x xs)) (s x (foldr A B z s xs))) →
(indList : (A : Ty) → (P : Tm (List A) → Type) → P (nil A) →
  ((x : Tm A) → (xs : Tm (List A)) → P xs → P (cons A x xs)) →
  (xs : Tm (List A)) → P xs) → …
```

For the goal
`Eq (List A) (foldr A (List A) (nil A) (λ x r. cons A x r) xs) xs`,
Canonical returns the following term, a derivation in these rules
(induction on the list, the fold's rules and congruence of `cons`), its
motive synthesized:

```
indList A (fun xs ↦ Eq (List A) (foldr A (List A) (nil A) (fun x r ↦ cons A x r) xs) xs)
  (foldrNil A (List A) (nil A) fun x r ↦ cons A x r)
  (fun x xs ih ↦
    trans (List A) (foldr A (List A) (nil A) (fun x r ↦ cons A x r) (cons A x xs))
      (cons A x (foldr A (List A) (nil A) (fun x r ↦ cons A x r) xs)) (cons A x xs)
      (foldrCons A (List A) (nil A) (fun x r ↦ cons A x r) x xs)
      (congCons A x (foldr A (List A) (nil A) (fun x r ↦ cons A x r) xs) xs ih))
  xs
```

The encoding is in higher-order abstract syntax, and Geb's checker of
Gödel's T works with de Bruijn contexts and hypotheses; the terms found
were not decoded into Geb certificates and checked, so they establish
which encodings search well, not a working route. Four conclusions
follow from the measurements, within their small number.

* With the rules as axioms, Canonical finds derivations of a few steps
  with a synthesized motive, and those that chain several equational
  steps take minutes or are not found, as its paper reports of
  equational problems. Explicit rules of congruence, which Geb's checkers
  have, served better than a Leibniz eliminator here.
* With the computation rules as reduction rules, the same theorems are
  found in seconds, the search being left the induction and its motive.
  This is the configuration of the first stronger checker, a checker with
  a step of conversion to a normal form under named rules: a term found
  against reduction rules is a certificate of that checker, which reaches
  the metalogic's derivations through the translation that admits it.
  Canonical returns such proofs as `simp only` steps with the equations
  it rewrote by, which is the information that translation needs.
* Programs from examples are not found, the released tactic lacking the
  mode for synthesis; they remain the enumerator's.
* Canonical-min, without the heuristics and parallelism of the solver in
  Rust, did not find the shortest derivation in 60 s; it specifies the
  algorithm rather than serving as a solver.

The first route below has a prototype, `Geb/Prototypes/LF/`: canonical LF
{citep HarperLicata2007}[], in which every expression is β-normal and
η-long and an application is a head with its spine, as in Canonical's
format, with hereditary substitution and its judgements decided by a
fold, the formation of a signature among them; its extension by rewrite
rules on constants {citep CousineauDowek2007}[], which Canonical's
reduction rules are; and a fragment of the internal language of the free
topos with a natural numbers object, list objects and rose-tree objects
as a signature:
object types, terms in higher-order abstract syntax, and derivations by
reflexivity, the substitution of equals, the computation and η rules,
extensionality and induction, with the computation rules also given as
rewrite rules. The
library `GebExperiments` translates a goal of that signature to
Canonical's input and each term returned back to canonical LF, where the
prototype's checker decides it, and then decodes it to a certificate of
the internal language and checks it (`lake exe lf-canonical`): a term of
pure LF to a derivation of the checker of `Geb.FreeTopos.Internal`, and
a term found modulo the rules to a certificate of the checker with a step
of conversion beside it (`Geb/Prototypes/LF/Topos/ProofsMod.lean`),
which takes the step where LF compares types after computation. A term
of pure LF decodes to a derivation the checker accepts
(`Geb/Prototypes/LF/Topos/ProofSound.lean`): the signature's fold is the
language's fold, whose start and step may mention the variables around
it, and its computation rules are the checker's. The decoding applies to
goals whose outermost parameters are of `tp`, the object variables,
and whose other parameters are term variables and hypotheses, so
symmetry and transitivity, stated for every type, decode to theorems in
one object variable; the fold at one, whose step is a parameter of a
family of functions, which no variable of the language is, is checked
in LF alone. On an AArch64 host under WSL2 with sixteen logical
processors exposed (Arm Cortex-A725), with Canonical at revision
`2fbbf4a` (tag `v4.38.0-rc1`) of the fork of CanonicalLean that
`lake-manifest.json` pins, under Lean v4.38.0-rc1, the signature
with its list, rose-tree, congruence, coproduct and initial-object
declarations, every declaration offered, and a timeout of 120 s, every
term returned checked:

:::table +header
*
  * Goal
  * Pure LF
  * Modulo the rules
*
  * Symmetry and transitivity of equality
  * Found, under 30 ms each, by substitution of equals
  * The same
*
  * Congruence of `succ`
  * Found, 3 ms, by congruence
  * Found, 3 ms, by congruence
*
  * `natRec C z s (succ zero) = s z`
  * Found, 339 ms, by the fold's rules and substitution of equals
  * Found, 4 ms, by reflexivity
*
  * `n + 0 = n` and `m + succ n = succ (m + n)`
  * Found, 6 ms or less each, by a rule of the fold
  * Found, 2 ms or less each, by reflexivity
*
  * `0 + n = n`
  * Found, 647 ms, by induction
  * Found, 6 ms, by induction and congruence
*
  * `succ m + n = succ (m + n)`
  * Not found in 120 s
  * Found, 23 ms, by induction and congruence
*
  * `lam (λ x. x) = lam (λ x. app (lam (λ y. y)) x)`
  * Found, 370 ms, by extensionality and β
  * Found, 2 ms, by reflexivity
*
  * `foldr cons nil xs = xs`
  * Found, 6.3 s, by induction
  * Found, 43 ms, by induction and congruence
*
  * `foldr cons nil xs = xs` for every element type
  * Found, 14.3 s, by induction
  * Found, 42 ms, by induction and congruence
*
  * Uniqueness of the right fold, its hypothesis at a construction an
    equation of functions
  * Not found in 120 s
  * Not found in 120 s
*
  * Associativity of appending
  * Not found in 120 s
  * Found, 8.7 s, by induction and congruence
*
  * `foldr cons nil (foldr cons nil xs) = xs`, the theorem
    `foldr cons nil xs = xs` for every element type declared past the
    signature
  * Found, 290 ms, by the theorem at `nat` twice and substitution of
    equals
  * Found, 356 ms, the same
*
  * `foldr cons nil (foldr cons nil xs) = xs` for every element type,
    with the same theorem
  * Found, 520 ms, by the theorem at the object variable twice and
    substitution of equals
  * Found, 242 ms, the same
:::

The times of this table and of the table of the quotient's goals below
are those of one run of every goal; a second run, with a timeout of
60 s, found the same goals, each taking 100 ms or more in both runs
within a factor of 3.1 of its time in the first, shorter times varying
more. A term found may apply congruence by the identity function to
a proof in one run and not in the other, which the descriptions leave
out.
Every term found for a goal of the internal fragment decoded to a
certificate of the language that its checker accepts, in its object
variables, the declaration of
congruence among those offered: in pure LF a
derivation of the checker of `Geb.FreeTopos.Internal`, and modulo the
rules a certificate of the checker with a step of conversion, the
stronger checker of the second conclusion above. The base checker
compares the sides of an equation after the derivation's rewriting and
does not compute, so of the terms found modulo the rules only the
congruence of `succ`, which computes nothing, is one of its derivations.
The signature declares congruence, a function applied to equal terms,
beside the Leibniz eliminator from which it is derived and to whose
derivation it decodes, following the first conclusion: explicit
congruence serves search better. Without it, the associativity of
appending was not found in 300 s in any regime, though a proof written
by hand decodes to a certificate the conversion checker accepts; with
it, the associativity is found modulo the rules, and the proofs by
induction modulo the rules are found faster. The uniqueness of the fold, found in seconds
with Lean's `List` and its fold's equations as reduction rules, is not
found here, its hypothesis at a construction an equation of functions
that a proof must apply.

The search may be offered only the declarations relevant to a goal:
those it mentions and those their types mention, closed under adding
every declaration other than a type former whose type mentions only
declarations so reached, which are the rules and term formers that speak
of the goal's types. Offered only those, every goal found before was
found again, most in less time, modulo the rules
`succ m + n = succ (m + n)` in 10 ms rather than 23 ms, and the
associativity in 5.9 s rather than 8.7 s.

Addition is the fold of its second argument from the first by the
successor, a fold with a parameter. The measurements agree with the
second conclusion above: the goal that needs both an induction and
computation under its hypothesis is found only modulo the rules, where
the search is left the induction and its motive.

Goals are also posed in the signature of a development (item 15 below),
each the declaration of a theorem of the internal language. The quotient
of the pairs of natural numbers by the relation of equal sums, declared
on the definition of addition with the descents of the sum and of the sum
with zero added, gives the following, every declaration offered, with a
timeout of 120 s, every term returned checking in LF:

:::table +header
*
  * Goal
  * Pure LF
  * Modulo the rules
*
  * The descent of the sum at an image is the sum
  * Found, 5 ms, the computation of the descent
  * Found, 4 ms, the computation of the descent
*
  * The descent of the sum at the image of `(m, 0)` is `m`
  * Not found in 120 s
  * Found, 7 ms, by substitution of equals into the computation of the
    descent along the unfolding of addition
*
  * A pair and the pair whose second component has zero added have one
    image
  * Found, 3164 ms, by congruence of the projection and the computation of
    the fold substituted into the unfolding of addition
  * Found, 6 ms, by congruence of the projection and the unfolding
*
  * The two descents agree on every element of the quotient
  * Not found in 120 s
  * Found, in 23.8 s and in 15.4 s in two runs, by induction on the quotient,
    its premise the two
    computations of the descents and the unfolding of addition
:::

Every term found decoded to a certificate its checker accepts. Modulo
the rules, the application of a theorem decodes with a step of
conversion from its instance to the formula it proves, so that the term
found for the descent at the image of `(m, 0)`, which applies the
computation of the descent at a pair, an instance normal only after the
computation rules of pairs, decodes to a certificate the conversion
checker accepts. Offered only
the relevant declarations, the first three goals are found as before;
the agreement of the descents is not found in 120 s, the projection, the
induction on the quotient and the computations of the descents excluded,
their types mentioning the product, a type former the goal does not
mention.

A release of Canonical is a GitHub release named after a Lean version,
holding the solver's native library and the package's Lean build; Lake
fetches it for the tag naming the checked-out revision, and the solver's
source is not published, so only a revision a release tag names can be
used. The experiments follow the latest version tag. A release replaced
under its tag leaves an existing checkout without a tag at its revision
until its tags are fetched again with `--force`, and a release built for
another Lean version brings a Lean build that the toolchain cannot load:
its unpacked `lib/lean` and `ir` directories, under the package's
`.lake/build`, are removed so that Lake builds them from source, the
native library kept.

The signature grows toward the language one datatype at a time, each
step with the adequacy of its encoding of types and terms, the
compositionality of its decoding, and the soundness of the decoding of
its proofs, in this order:

1. Complete. The natural numbers, with the language's fold, whose step
   is an LF abstraction over the value, its computation rules, also as
   rewrite rules, and induction.
2. Complete. Lists: the list type, the empty list and construction, the
   fold, its step an LF abstraction over the element and the value, its
   computation rules, also as rewrite rules, and induction.
3. Complete. The executable decodes each term found and checks it with
   the checker of `Geb.FreeTopos.Internal` as well as LF's, so that a
   measurement reports certificates of the language, and the goals of
   the earlier table, `foldr cons nil xs = xs`, the uniqueness of the
   right fold and the associativity of appending, are posed in the
   signature and run end to end. The experiments' bridge to Canonical
   follows the interface of its latest release.
4. Complete. The language's induction on rose trees with the induction
   hypothesis proves a formula of a rose tree innermost in any context,
   under hypotheses, as the inductions on the natural numbers and on
   lists do. Its form as the uniqueness of the fold, which the signature
   does not use, keeps a context of the tree alone.
5. Complete. Rose trees of natural-number labels: the rose-tree
   object, construction, the fold, its step an LF abstraction over the
   pair of the label and the list of the children's values, its
   computation rule, also as a rewrite rule, and induction, decoding to
   the language's induction with the induction hypothesis.
6. Complete. Rose trees of labels of any type: the same, the label type
   an argument of each constant, as the element type is of the constants
   of lists.
7. Complete. Binary coproducts and the initial object: the coproduct
   object, the injections, the case analysis, a term of the exponential
   from the coproduct applied to the pair of the functions from the
   summands as the language's primitive is, its computation rules, also
   as rewrite rules, case analysis on a coproduct as a proof rule,
   decoding to the language's case analysis on a fresh variable, and
   every formula from a term of the initial object, decoding to the
   language's rule of the initial type.
8. Complete. Object variables, so that a goal is polymorphic in its
   types: the outermost variables of `tp` of an LF context are the
   object variables of the theorem it decodes to, and a type mentioning
   them is encoded and decoded at the offset of the variables of terms
   in scope, the object variable of index `j` being the LF variable
   `j` past them. The soundness of the decoding of proofs holds at
   every arity.
9. Complete. Earlier theorems: a theorem of a development in no object
   variables is a constant past the signature, the product over the
   families of terms of its variables' types of the arrows from the
   families of proofs of its hypotheses into that of its conclusion,
   and its application decodes to the language's application of the
   theorem's entry. The soundness of the decoding of proofs holds in
   every extension of the signature by such theorems.
10. Complete. Earlier theorems in object variables: the declaration of a
    theorem begins with a product over `tp` for each object variable,
    and its application decodes to the application of the theorem's
    entry at the types its leading arguments decode to. Decoding
    commutes with the substitution of a type for an object variable,
    the types substituted where the context's variables of terms and
    proofs are renamed away, so the soundness of the decoding of proofs
    holds for theorems at every arity.
11. Complete. Definitions and their unfolding: a definition of the
    language is a constant past the signature, the product over `tp`
    for each object parameter of the products over the families of
    terms of its parameters' types into the family of terms of its
    value's type, and its application decodes to the language's
    application of the definition, so that the encoding is adequate in
    every extension of the signature by definitions. Its unfolding is a
    further constant, the theorem that the definition at its variables
    equals its body, whose application decodes to the language's
    unfolding at the equation's left side, and, modulo the rewrite
    rules, to the unfolding with both sides normalized after it. The
    soundness of the decoding of proofs holds in every extension by
    definitions the language admits, their unfoldings and theorems, the
    unfoldings well formed by the admission of their definitions. Canonical proves
    `add m 0 = m`, stated with a definition of addition, in pure LF by
    the substitution of the unfolding into the computation of the fold,
    and modulo the rewrite rules by the unfolding alone.
12. Complete. Object definitions: the type operations are a table,
    each operation of the combinators paired with its number of
    arguments and its constant, and an object definition, an operation
    building a type from its object parameters, opaque since types are
    compared as terms, is a further row whose constant is past the
    signature, the products over `tp` into `tp`. A constant decodes to
    the operation the table pairs with it where that operation is
    encoded by it, so that an object definition whose operation is a
    built-in one is shadowed by it; the adequacy of the encoding and the
    soundness of the decoding of proofs hold in every extension whose
    object definitions are the globals' and whose operations are unique.
13. Complete. Primitive arrows: a constant of the language that a term
    applies to objects and terms, a definition or a primitive arrow, is
    declared by its rank, a primitive arrow's one parameter of its
    domain and its value of its codomain, so that one constant of the
    extension's table, and one proof of each property of the encoding,
    serves both. The primitive arrows the signature's own constants
    encode keep their encoding, and the table names none of them; the
    adequacy of the encoding and the soundness of the decoding of proofs
    hold in every extension by primitive arrows of types.
14. Complete. Quotients: the quotient type a development declares is an
    object definition and its projection a primitive arrow, so that both
    are constants of the extension as items 12 and 13 declare them. The
    induction on the quotient is a further constant, declared as the
    signature's case analysis on a coproduct is, with the motive an LF
    abstraction and the premise its proof at the projection's image of a
    variable; its application decodes to the language's induction on the
    quotient, and the soundness of the decoding of proofs holds in every
    extension by inductions on quotients whose projections project onto
    coequalizers.
15. Complete. The signature of a development: a development's constants
    and environment determine the extension's table, each object
    definition, definition, primitive arrow, unfolding, induction on a
    quotient and well-formed theorem it has, and the declarations of its
    entries; where that extension is formed, the operations of its type
    operations are unique and its table names each constant once, which
    the construction decides, it is an extension of the kind items 9 to 14
    describe, so that the soundness of the decoding of proofs holds in the
    signature of every development whose primitive arrows include those
    the signature's own constants encode. A descent, a primitive arrow
    with the theorem of its computation, enters it as those constants do.

The route is an experiment, complete with item 15: the signature
encodes the fragment of the natural numbers, lists, rose trees, binary
coproducts and the initial object in any number of object variables, and
the declarations of a development, and the decoding of its proofs is
sound in the signature of every development. The Geb-native refinement
below is the implementation meant to last, the first work after the
bootstrap, and the measurements inform its grammar of heads and rules:
computation given as rewrite rules leaves the search the inductions and
their motives; congruence declared beside the substitution of equals,
from which it is derived, brings within reach proofs not found without
it; and a selection of the
declarations relevant to a goal that closes over the types the goal
mentions excludes the induction on a quotient whose projection's domain
the goal does not mention.

The operations that transfer to Geb are three: each unknown has its
declaring context and an explicit substitution at each use, and a
candidate application is its head with all its argument holes; a check
needing an unassigned hole is suspended on it while independent checks
continue; and a step chooses a hole and a head, allocates the argument
holes together, resumes the checks waiting on that assignment, rejects
the branch when a constraint fails, and undoes its assignments and
constraints on backtracking. Two routes implement them:

:::table +header
*
  * Route
  * Benefit
  * Work required
*
  * Encode Geb's derivations as a signature for Canonical
  * Exercises an existing, parallel search at once
  * Specify the signature, scoping, substitution and decoding exactly;
    decode each found term into a Geb derivation and check it; a Lean
    proof of an analogous statement alone is insufficient
*
  * Implement refinement over Geb's terms and derivations
  * Uses the actual language and checker; a bounded search written in
    Geb survives the bootstrap
  * Contextual metavariables and suspended constraints; checking,
    branching and reduction adapted to partial syntax
:::

The second is the implementation meant to last, and the first serves
experiment. The Geb-native search starts from the finite grammar of
selected heads and proof rules for actual obligations; for logical goals
it searches for a Geb derivation of the sequent, and for computational
goals it shares the holes of a candidate term with the derivation of its
required property, which needs no dependent types in Geb's object
language. It reuses the internal-language prover of
`Geb/Prototypes/FreeTopos/Internal/Prove.lean`, scoped matching of
theorems, normalization producing certificates, function extensionality,
case analysis and combinators of induction, whose matcher handles
supplied terms, suspension and shared unknowns being additional work
rather than an existing general unifier; normalization in search uses
justified computational equations and does not treat equality in the
metalogic as decidable by normalization. Where Canonical-min keeps
suspended work as closures of Lean, a first implementation in Geb keeps
it as explicit finite work items carrying contexts and substitutions,
resumes only those an assignment affects, and bounds search and reduction
by a natural number, returning unfinished state when the bound is spent,
so that each run is a total operation of System T that the host may
repeat; a heuristic entropy in floating point is not needed at first.

Its obligations are separate: checking every completed candidate gives
correctness of accepted results through the existing checker; correct
pruning also needs that a rejected partial state has no valid completion;
and completeness also needs coverage of the chosen grammar, correct
scoping and backtracking, and fair exploration as bounds grow. An
exhausted finite run establishes none of the global claims. The first
experiment compares refinement with typed enumeration on one finite
grammar, with composition, repeated holes under binders, a proof
constraining an earlier witness, and a fold stuck on an unknown argument;
it replays every certificate and records nodes searched, reduction, time
of checking and size of certificates; the search for induction motives
follows once the basic constraints work, the existing combinators of
induction serving meanwhile. It needs contextual holes richer than
{name}`Geb.Kernel.fillHole`.

Nothing in the source format is needed beyond the syntax of holes; the
checker of holes is written to suspend, so that it serves as the
search's checker; and the Geb-native refinement, the first work after
the bootstrap, is the lasting implementation. Canonical is a dependency
of the package for experiments throughout the bootstrap (the decision on Canonical). It enters
`lakefile.toml` at tag `v4.34.0`, which was measured to build and run
under the repository's toolchain, and has no dependencies of its own. The
experiments form a library of their own that no module of `Geb`
or `GebTests` imports, so a default build never fetches its
solver library, and committed experiments call the solver as a program,
the tactic leaving `sorry`, which committed code excludes, and check what
they decode with Geb's checkers, the first route above. `TODO.md`
§ Triggers records the condition for removing it: everything done or
planned with it written in Geb, or writable in Geb by the Geb-native
search.

### Proof scripts and certificates
%%%
tag := "proof-scripts"
%%%

Before many proofs are written in Geb, the durable artifact is fixed.
Scripts are the source. A certificate is kept with its statement, theory
and profile, dependencies and format, and replayed, or translated by a
certified translator, when rules or encodings change. Certificates,
derivations under the fixed rule set, are cached artifacts of the build,
keyed by the statement and the elaborated definitions it cites, and a
script that fails after a change of the prover falls back to its cached
certificate while it is repaired. The complete proofs about the
compiler's components have from 600000 to 1240000 nodes, so the cache
holds the form of shared certificates. The cache of a development
({ref "proof-cache"}[The cache of a development]) is the first form of
it: an item for each theorem, keyed by the theorem's statement and
script, whose derivation is taken as it stands where its transitive
definition dependencies and the statements before the theorem are the cache's, and is
otherwise checked with the present entries, those it cites renumbered by
the theorems' names and the definitions it names placed in the present
program by theirs; a script that does not change is not run after a
change of the prover. Its items are unshared derivations. The cache records
references from the statement, companion and derivations, including cited
statements, and follows them through definition bodies. It compares those
definitions after transporting their references into the present program.
The surface syntax is the
versioned `proofs` document of `bootstrap/authoring.geb`: statements over
the kernel's types, with a context of named variables and named
hypotheses, whose terms are the kernel's terms over the program's
definitions, translated as the program is; and scripts composing the
tactics written in Geb, whose names for the variables and hypotheses they
introduce are written in the script, and whose rules cite hypotheses and
earlier theorems by name ({ref "first-authoring"}[Writing a first Geb
development]). A theorem is followed in its certificate by its sides in weak
normal form, derived from it, by which a rule citing it rewrites, as the Lean
developments state their lemmas. The first authoring development reads,
converts, proves and replays those sources without Lean code of its own.
Their canonical and advanced encodings use the existing durable-document
retraction. Version 2 of the document states theorems also over the
internal language's own types and terms, in object variables, cites the
theorems of the documents it imports, a development's certificate holding
the imported theorems' declarations before its own, names the program it is
proved against where no manifest is given, and adds the tactics of
trees, of bits and of the rewriting under a test that the compiler
developments' deducers use
({ref "internal-statements"}[Statements over the internal language]). The
development of the lemmas of trees, `GebTests/Prototypes/FreeTopos/TreeCases.lean`
among the deducers, is stated and proved in that version under
`bootstrap/proofs/`, about the program of `bootstrap/expansion.manifest`, and
`scripts/tests/test-proof-scripts.sh` proves and replays it. A reader or
prover that rejects a development reports the theorem concerned and why,
which the host writes at the theorem's line and column; a script that
leaves a hole open, or does not prove its theorem, is reported at the hole
or at the step that fails, with its goal
({ref "proof-holes"}[Holes and goals]). The statements of
the developments of the evaluator's fundamental lemma, but for its lemmas
of addition, and of the datatype
language's soundness remain Lean values and their scripts Lean code, the
deducers under `GebTests/Prototypes/FreeTopos/`, which the provers'
agreement relates to the prover written in Geb. Version 3 of the document
reads truth and implication among the internal language's terms, the
definitions of `bootstrap/free-topos/logic.geb` after the program's, whose
rules begin a development's certificate, and adds the forms in scripts of
the tactics that the deducers of weakening and substitution compose: the
induction on trees with the
hypothesis at each child, the hypothesis at a child and its instances, the
instances of a hypothesis that equates functions, the introduction of an
implication and modus ponens, and the case analysis of a list that a
hypothesis mentions ({ref "hypothesis-scripts"}[Hypotheses and
implications]), which `scripts/tests/test-proof-scripts.sh` exercises.
A deducer composes them by a Lean program, over the bits of a
construction's label and the number of its children, and states its lemmas
about terms it takes from the translated program, the step of a
definition's fold among them. A script is one tree of tactics, in which the
case analysis of a bitstring to a number of bits proves the cases of a
label's bits by one script, read at each number of bits, or by the scripts
of the labels listed, and the alternative of two scripts proves by its
second what its first does not. A statement is written out, a document
abbreviating the types, the terms and the rules it repeats, and a theorem's
companion is given the normal form in which a deducer states the lemma,
with the definitions the deducer keeps folded; the tactics added with them
are those the deducers compose, the uniqueness of a fold with premises
that scripts prove, the instances of theorems and the searches under masks
among them ({ref "development-scripts"}[Abbreviations, folds and
searches]). A lemma about a fold states the rose tree's fold that the
kernel's fold translates to, applied to the kernel's step as the source
writes it. The developments by induction on trees, that weakening and
substitution preserve the types the kernel's type checker infers and that
the expansion of the datatype language is the identity on a program of
kernel forms, are so stated and proved under `bootstrap/proofs/`, the
companion of each lemma that rewrites being the theorem its deducer
states; `scripts/proofs.sh` proves and replays them. Version 4 of the
document reads the natural numbers, their zero, successor and fold, and
definitions of the internal language that a development declares, which
follow the connectives' among its constants and whose declarations follow
the connectives' rules in its certificate; its connectives are all those
of {name}`Geb.FreeTopos.Internal.Logic.defs`, with their rules
({ref "definition-scripts"}[Definitions and natural numbers]). The
development of the evaluator's fundamental lemma is begun in it: the
addition of natural numbers, by which the lemma counts the evaluator's
fuel, is declared, and its lemmas proved by the fold's computation and by
induction. Version 5 reads every connective as a term and accepts formula
conclusions and hypotheses. Its scripts compose the checked connective
rules, including quantifier introductions and eliminations, and apply
earlier formula theorems. `examples/authoring/Logic.proofs.geb` exercises
them through a proof transporting existential witnesses, saved and replayed
in the authoring record ({ref "formula-scripts"}[Formula statements and
proofs]). Version 6 adds the scripts by which a formula's proof reduces a
hypothesis, compares its goal with one and cites an earlier theorem as a
hypothesis, and the fundamental lemma of the evaluator is stated and proved
in it under `bootstrap/proofs/`: the folds of the type checker and of the
evaluator, which their sources do not name, are definitions of the
development, each writing its fold out, and the tests that the Lean
deducers decide by a search are decided by the case analysis of their
values ({ref "reduction-scripts"}[Reductions and cited theorems in formula
proofs]). Version 7 adds statements over the datatype language. The terms of
such a statement are a definition that the compiler types and erases after
the program's sources, with the instances of the declarations with type
parameters and the recognizers it refers to, and the statement is read from
that definition's erasure as a statement over the kernel, a binder naming
the hypothesis that its variable is a member of its datatype; the program
a development with such statements is proved against is the manifest's
followed by those definitions, which its certificate names. The library's
theorems over its datatypes are stated so
({ref "typed-statements"}[Statements over the datatype language]). Version 8
adds the script of the case analysis of a member of a datatype, which
proves a goal under the hypothesis of membership at each constructor and
refutes the hypothesis at every other tree
({ref "member-cases"}[The case analysis of a member of a datatype]). The
datatype language's soundness at an atom is stated and proved under
`bootstrap/proofs/`, about the program of
`bootstrap/datatype-soundness.manifest`, in a document that imports the
fundamental lemma's lemmas
({ref "datatype-atom"}[The soundness of the datatype language at an atom]).
The eight keyword cases of `DatatypeList.lean` are stated and proved in
`datatype-list.proofs.geb`, which imports the atom document, and the
soundness at an application of `DatatypeApply.lean` in
`datatype-apply.proofs.geb`, which imports the list document, with the
equations of the stages at an application as hypotheses, which
`datatype-stages.proofs.geb`, importing it, proves. The soundness at an
abstraction of `DatatypeApp.lean` and `DatatypeLam.lean` is stated and
proved in `datatype-lam.proofs.geb`, which imports that document, the
soundness at the lists headed by an atom that no keyword names and by a
list, of `DatatypeAssembly.lean`, in `datatype-assembly.proofs.geb`,
which imports that one, and the soundness at the representation of a
datatype's member, of `DatatypeData.lean`, in
`datatype-data.proofs.geb`, which imports the assembly document. The
soundness at a datum, of `DatatypeDatum.lean`, is stated and proved in
`datatype-datum.proofs.geb`, which imports the representation document.
`datatype-folds.proofs.geb` also imports the assembly document and proves
soundness at the fold constants of `DatatypeFolds.lean`, using soundness
at an application spine for their further arguments.
`datatype-lists.proofs.geb` imports the representation and folds
documents and proves the soundness at every list, of
`DatatypeLists.lean`, given that at its elements and at the lists headed
by `datum`, `decode`, `case` and `cata`. From this list theorem,
`datatype-sound.proofs.geb` derives soundness at every tree under the
four keyword hypotheses of `DatatypeSound.lean`.
`datatype-case.proofs.geb` imports the documents of the soundness at a
decoding and at the fold constants and proves the soundness of the walk
of a clause's fields in a case analysis, of `DatatypeCase.lean`, given
that of the clause's body. From this document, `datatype-den.proofs.geb`
derives the denotations of the numerals, variables, lists, primitive
applications, binding and conditional the recognizer generator writes.
`datatype-walk.proofs.geb` proves that the writer's test of a constructor's
fields denotes a bit true exactly where the typing's walk of the fields
accepts them, and that the right fold of the test of the remaining children
denotes a bit true exactly where the walk's end holds.
`datatype-recognizer.proofs.geb` proves that the writer's test of a datatype's
constructors denotes a bit true exactly where some constructor of the
datatype's marker passes the typing's test, and that the writer's list of the
bits of the closure denotes the quotations of a tree's memberships.
`datatype-recognizer-fold.proofs.geb` proves that a datatype's recognizer, where
the writer gives one, defines the datatype's recognizer name over an
abstraction denoting a function which converges at the quotation of every tree
to a bit true exactly where the tree is a member of the datatype.
`datatype-constructor.proofs.geb` proves that the writer's list of a
constructor's fields denotes the list of the quotations of trees of which
the walk of the marker's fields holds.
`datatype-constructor-body.proofs.geb` proves that the node of a
constructor's position over the fields' values, coerced to the datatype,
denotes the quotation of a member of the datatype.
`datatype-constructor-lam.proofs.geb` proves that the writer's abstraction
over one binder denotes the closure of its environment over the body's
resolved term.
`datatype-constructor-nest.proofs.geb` proves that the definition the
expansion writes for a constructor, with or without a variable field, is
sound.
`datatype-program.proofs.geb` proves that checking a concatenation composes
the two runs, checking the markers selected by `Datatype.markersFirst`
appends them to the environment's markers in source order, and a run
from a rejected state preserves both the environment and the rejected name.
The reader's run in `datatype-program-read.proofs.geb` preserves failure. An accepted
definition appends the fresh name and resolved term, and an accepted abbreviation
extends the corresponding list of type or numeral abbreviations.
The expansion's step in `datatype-program-expand.proofs.geb` writes a definition's
or a function's expanded body and adds a type abbreviation to the declarations, and
its run preserves failure.
A run in `datatype-program-prefix.proofs.geb` that ends without failure began
without it, and the reversal of a list with a form after it is the form before
the list's reversal.
The expansion's step in `datatype-program-out-step.proofs.geb` from a state
with forms written ends in the state of the step from the state with none, with
the forms written before.
The expansion's runs in `datatype-program-out.proofs.geb` from a state with
forms written and from the state with none both fail or neither, and the former
writes the latter's forms before the forms written.
A name's index in `datatype-program-lists.proofs.geb` is kept in a list
before further names, and a name with none is indexed at the list's length
in the list with it after.
The typing's lookups in `datatype-program-lookup.proofs.geb` give a new name
its type and keep the others', and the reader's run extends its state's terms.
The reader's names in `datatype-program-inv.proofs.geb` remain names of
definitions, and the definitions' relation to the typing environment extends,
when a definition is read.
Where the kernel check in `datatype-program-kernel.proofs.geb` accepts a
program's terms, each has a type given those before it.
The body of a definition in `datatype-program-plain.proofs.geb` that the
expansion writes at a plain form is a source form.
`datatype-clauses.proofs.geb` imports the case document and proves the
soundness of the chain of a case analysis's clauses, of
`DatatypeClauses.lean`, given that of the clauses' bodies.
`datatype-case-sound.proofs.geb` imports the clauses document and proves
the soundness at every list the keyword of case analyses heads, of
`DatatypeCaseSound.lean`, given that at the list's elements and at their
children.
`datatype-cata.proofs.geb` imports the case-sound document and proves
the soundness of the walk of a structural recursion's clause's fields,
of `DatatypeCata.lean`, given that of the clause's body.
`datatype-cata-clauses.proofs.geb` imports it and proves the soundness of
a structural recursion's clause, of `DatatypeCataClauses.lean`.
`datatype-cata-chain.proofs.geb` imports the clauses document and proves
the soundness of the chain of a structural recursion's clauses, of
`DatatypeCataChain.lean`, given that of the clauses' bodies.
`datatype-cata-sound.proofs.geb` imports the chain document and proves
that the kernel's fold of trees converges at every tree, of
`DatatypeCataSound.lean`.
`datatype-cata-core.proofs.geb` imports it and proves the soundness at
the typing's node of a structural recursion, of `DatatypeCataCore.lean`,
given that at the scrutinee and at each body.
`datatype-cata-src.proofs.geb` imports the core document and proves the
soundness at every list the keyword of structural recursions heads, of
`DatatypeCataSrc.lean`, given that at the list's elements and at their
children.
`datatype-closed.proofs.geb` imports the soundness document and the
structural recursions' sources document and proves the soundness at every
tree without hypotheses, of `DatatypeClosed.lean`.
`datatype-program-empty.proofs.geb` imports the closed document, the
constructors' nesting document and the program documents `out`, `inv`,
`kernel` and `plain`, and begins the chain of the `datatype-program-*`
documents, each importing its predecessor, that proves the developments of
`programSoundGroups` in `DatatypeProgramSound.lean`, ending in the soundness
of a whole program (`datatype-program-sound.proofs.geb`) and its statement as
one formula without hypotheses (`datatype-program-closed.proofs.geb`).
The syntax of statements and proof scripts is a step of the sequence
({ref "authoring-sequence"}[The sequence and its
acceptance]). It adds no rule to the metalogic: a script is a program for
one prover, and its certificate is checked as any other is.

### Further requirements
%%%
tag := "further-requirements"
%%%

Before substantial authoring, each of the following has at least the
contract stated. The third column gives a requirement's state, one of
the five the section on status defines, with what meets it and what
remains. Of what remains, the bootstrap requires the proofs that the
verification boundary names; every other remainder is deferred until
after the bootstrap.

:::table +header
*
  * Requirement
  * Minimum contract
  * State, and what remains
*
  * Schema and feature versions
  * Syntax, core, annotations, certificates and semantic profile are
    identified separately; an unsupported mandatory feature is rejected
    and an optional field kept opaque.
  * In progress. A document's profile names its syntax, the schema of
    its annotations and the format of its prose, each with a version, is
    rejected at a version or at a field of `(crit …)` its host does not
    read, and keeps its further fields
    ({name}`Geb.Kernel.Document.Profile.check`,
    {name}`Geb.Kernel.Document.readStrictDurable_printCanonDurable`). A
    manifest names its edition; an image its format version and kernel profile
    ({name}`Geb.Kernel.readImage`); a definition's payload its schema
    and the kernel's profile, `geb-def/v1` and `geb-kernel/v1`
    (`Geb/Prototypes/Kernel/Identity.lean`); and the envelope of a
    certificate or of a cache its format, its theory, the profile of its
    document and its compiled program (`GebHost/Authoring.lean`).
    Remaining: the certificates of `bootstrap/certificates/`, tables of
    numbers that name no format and no theory
    (`GebTests/Prototypes/FreeTopos/Stored.lean`), each replaced by an
    enveloped certificate as its development is stated in a proof
    document, deferred until after the bootstrap. The image's format and kernel profile are
    separate fields; migration from the implicit-profile format preserves
    the decoded tree ({name}`Geb.Kernel.readImage_migrateImage`).
*
  * Persistent data
  * Serialized values, tags of datatype constructors, examples and saved
    inputs of programs are versioned interfaces; migrating code does not
    migrate values stored outside it.
  * In progress. A serialized tree is an image, whose format is
    versioned. A constructor's tag is its position among the
    constructors of its declaration, which the program's edition reads
    ({ref "authoring-state"}[The sources and what the guarantees leave
    out]), so that a declaration keeping an earlier representation
    writes a constructor at each position it passes over, as `Tx` of
    `bootstrap/stage1/typing.geb` does. An example is a note of the
    document's schema, and a record keeps a development's inputs with
    their digests ({ref "first-authoring"}[Writing a first Geb
    development]). In `examples/value-migration/`, a saved light names
    its datatype and encoding version. The executable migration reads
    the old constructor tag and writes the corresponding new one.
    The client template saves its setting in the envelope of the library's
    module `Saved`, and the upgrade from its previous revision migrates the
    setting that revision saved (`scripts/tests/test-client-upgrade.sh`).
    A change of a certificate's encoding is detected by replay of the
    committed records
    (`scripts/authoring.sh check`, `scripts/tests/test-preservation.sh`).
    The record migration covers proof-source version 1 to 2.
    Remaining, deferred until after the bootstrap: the migration of a
    stored value of a datatype of code (reflection, below).
*
  * Library behavior
  * Dependencies are frozen; an implementation is replaced only with
    proved equality for the observations its interface permits, or kept
    under its old identity (the compatibility contract).
  * Complete. A program's dependencies are the sources its manifest
    lists, in their order and below its directory, and a proof
    document's the documents it imports
    ({ref "files-editions"}[Files, editions and the host boundary]); a
    record keeps them with the compiler's image and the Lean it emits,
    the proof runner, the toolchain and the lockfile, each by its
    digest. The checker, the translation, the prover and the tactics
    written in Geb replace those written in Lean by equality proved at
    every input ({ref "logic"}[The logic]), and the prover's contract
    with its clients is stated
    ({ref "compatibility-contract"}[The compatibility contract]).
    The external client pins a library checkout as a submodule, or a
    release of the host executables and the library's sources by the
    digests of its archives. Published references by digest: waiting on
    the store and the freezing of the identity-bearing format, which
    follow the bootstrap.
*
  * Verification boundary
  * Which steps of parsing, elaboration, serialization, code generation
    and host execution are proved and which tested is stated. The
    bootstrap requires the elaboration of modules and the serialization
    of images to be proved: the elaboration of modules written in Geb,
    with its tries, and the serializer written in Geb, each proved in
    Lean to agree with its Lean counterpart at every input, and the
    reader of images proved to retract the writer. The other steps the boundary gives as tested
    remain tested, and their proofs follow the bootstrap
    ({ref "after-the-bootstrap"}[After the bootstrap]).
  * Complete. {ref "verification-boundary"}[The verification
    boundary] states of each step what is proved and what is tested.
    Proved: the retraction of the reader of images over the writer and
    the agreement of the serializer, at every tree whose serialization
    has fewer than `2 ^ 64` bits, and the agreement of the elaboration of
    modules, at every S-expression the reader writes and so, composed
    with the reader, at every text.
*
  * Reproducible builds
  * Source, the closure of dependencies and the compiler profile are
    kept; the identities of document, checked core and generated
    artifacts are distinct; a corpus of previously accepted programs is
    kept.
  * Complete for a recorded development. `scripts/preserve.py record`
    keeps the sources as written, the proof document with the documents
    it imports, the compiler's image and the Lean it emits, the proof
    runner, the closures of their Geb sources, the toolchain and the
    lockfile, with the digest of each and of the host's executables,
    which it identifies and does not keep
    ({ref "first-authoring"}[Writing a first Geb development]). The
    canonical source documents, the checked image, the elaborated
    definitions and the certificate are files of their own in a record.
    The corpus is the committed records of `examples/authoring/` and
    `examples/roundtrip/` and the compilers' image and emitted Lean,
    each regenerated or replayed in continuous integration. A code-only
    record retains the program and compiler. Checking it recompiles the
    archived sources, rechecks the examples and compares the canonical
    documents, image and elaborated definitions.
*
  * Diagnostics
  * A structured result of success or error with its source occurrence;
    an empty output of the compiler is not an interface for developers.
  * The compiler's `mainReport` entry returns its result with the rejecting
    stage and occurrence on failure. `geb-compile` and `geb-author` report what rejects a
    program or a development as `FILE:LINE:COLUMN: error: MESSAGE`, at
    the declaration, the theorem, the hole or the step concerned, exit
    with a nonzero status and leave an existing output in place
    ({ref "editing"}[Editing], {ref "proof-holes"}[Holes and goals]).
    The host maps the failing vertex to the original operand and reports
    its expected and actual types, for kernel prefixes and for the
    datatype language's typing, and reports the obligations of the holes
    of the datatype language ({ref "improvements"}[Improvements]).
*
  * Editing and recovery
  * Incomplete documents, obligations of holes and unattached annotations
    are saved; drafts are distinguished from accepted programs; updates
    of several artifacts are atomic.
  * In progress. A document with holes reads, prints and converts as any
    document does, and the obligations of its holes are a function of it
    and of its program, which `geb-kernel holes` and `geb-author check`
    display. A comment that no vertex of the core holds stays in the
    document and is reported as unattached
    ({name}`Geb.Kernel.SourceAnnotation.Annotated.unattached`). A
    program with an open hole is not reported as complete, and a
    development with an obligation has no certificate. A cache keeps
    the theorems a run proves beside those it does not, and a cache and
    a record are each put in place by a renaming. Remaining: a text
    that does not read is no document, the editors' recovery of its
    readable parts serving navigation alone; a certificate, an image
    and emitted Lean are written in place; and no update of several
    artifacts but a record's is atomic. These are deferred until after the
    bootstrap, to a store that publishes coordinated updates or an editor
    service that persists drafts, which would consume those guarantees.
*
  * Performance and limits
  * Exhaustion of resources is distinct from falsity and from
    ill-typing; representative operations of editing, checking and
    compiling are measured; implementations may improve without promising
    equal cost.
  * In progress. A search is bounded by the budgets its script writes,
    and a script that does not prove its theorem within them is
    reported as not proving it, which refutes nothing; a theorem whose
    sides have no weak normal forms within the budget, and a program
    whose holes' types do not unify within theirs, are reported as such
    (`bootstrap/authoring.geb`, {name}`Geb.Kernel.Holes.unifyDefs`).
    The checks and the searches are measured
    ({ref "checking-cost"}[The cost of checking]), and the compilers by
    `scripts/bench-bootstrap.sh`. Failed `normalize` and `reduce` steps now
    distinguish a reached reduction-fuel boundary from an unequal result
    at the requested depth. Remaining, deferred until after the
    bootstrap: reporting exhaustion of the case-split budgets of other
    search steps. The reader's stack grows
    with the input length. The serializer's list processing uses data
    accumulators, with the remaining node count following tree depth.
    {ref "improvements"}[Improvements] gives the compiler's time on the
    bootstrap's programs, the symbol-index measurements and the editor
    operations to measure across a change of buffer.
*
  * Reflection
  * Representations of code are distinguished from ordinary data; which
    structural observations are stable, and how quoted schemas migrate,
    is stated.
  * In progress. A quotation and a datum are forms of their own, which
    the elaboration of modules, the expansion, the typing and the
    migration to digests read apart from terms
    ({ref "modules"}[Modules], {ref "datatype-completion"}[The datatype
    language's completion], {ref "content-identity"}[Content
    identity]). The stage-1 compiler declares the forms, the types and
    the terms it computes on as datatypes, distinct from the trees. The
    stable observations are the labels of the kernel's types and terms
    and the indices of {name}`Geb.Kernel.prims`, which are only extended
    ({ref "speed-and-second-host"}[Speed and a second host]). Remaining,
    deferred until after the bootstrap: how a quoted value of a datatype of code migrates when the
    datatype's declaration or the kernel's labels change, which is the
    remainder of persistent data above, such a value being a stored
    value of a datatype.
*
  * Host protocols
  * Contracts of bytes, framing, errors and types of entry points are
    fixed independently of files, the width of machine words and the
    names of backends (files, editions and the host boundary).
  * Complete. Kernel programs are pure, and the driver alone reads
    and writes files. An entry point is a definition of type `T → T`
    ({name}`Geb.Kernel.runEntry`), its input a file as the tree of the
    leaves of its bytes and its output the bytes of the labels of a
    tree's children, a label beyond a byte being rejected
    ({name}`Geb.Kernel.Command.runBytes`). A manifest names its
    program's entry points, which the driver requires the program to
    define; a failure is a message on standard error and a nonzero
    status, the output left in place; a label is a natural number, so
    that no contract names a machine word; and the table of primitives
    is only extended. A program chooses the files it reads and writes by
    requests of a versioned protocol, which fixes the encodings of paths
    and bytes and returns a failure of the file system to the program as a
    result ({name}`Geb.Kernel.Requests.next`,
    {ref "files-editions"}[Files, editions and the host boundary]), and
    the editor runs a program on a file and with requests
    ({ref "editing"}[Editing]). General typed entry points and
    step-bounded execution with resumption follow the bootstrap, with the
    second host. The proof runner uses its own entry
    through emitted Lean.
:::

Most remaining reports and indexes can be derived from the documents
already kept. A downstream project must supply its dependency revisions
and the meaning and version of the data it writes. Those choices enter
the project when the library is shared or the first value is saved.
Whether a definition is generic in a type is supplied by its author
likewise, and its recovery from copies at each type is by hand, so
polymorphic definitions precede the library's modules
({ref "polymorphic-definitions"}[Polymorphic definitions]).

#### The verification boundary
%%%
tag := "verification-boundary"
%%%

The path from a source's text to a running program and to a checked
theorem passes through the steps below. A step is proved where a
theorem of Lean states it at every input, and tested where the tests
compare its results at the inputs they hold. An agreement is the
equality, at every input, of a program written in Geb with its Lean
counterpart. It is stated of the Lean the compiler emits from the
program, and it is of the program itself where the loading of that Lean
is proved, which the row of the emitted Lean states.

:::table +header
*
  * Step
  * In Lean
  * Written in Geb
*
  * Text to document
  * Proved: each reader retracts its printer, in the authoring profile
    ({name}`Geb.Kernel.Document.readDoc_print`) and in the strict
    encodings ({name}`Geb.Kernel.Document.readStrictDoc_printCanonDoc`,
    {name}`Geb.Kernel.Document.readStrictDoc_printAdvancedDoc`), and the
    kernel's reader reads a document's S-expressions by its definition
    ({name}`Geb.Kernel.readSExps`). Tested: the erasure of notes
    ({name}`Geb.Kernel.Document.erasedText`)
  * Agreement proved: the lexer and the reader of `bootstrap/reader.geb`
    agree with {name}`Geb.Kernel.Document.lex` and
    {name}`Geb.Kernel.readSExps` on every text, and the reader followed by
    the elaboration of modules with Lean's (`tokenize_eq`,
    `readSExps_eq`, `readExpand_eq` of
    `GebTests/Prototypes/Kernel/ReaderMirror.lean`). Tested against
    Lean's: the tokenizer (`GebTests/Prototypes/Stage0.lean`). No printer
    of documents is written in Geb
*
  * Resolution of names, and the printer of terms
  * Proved: the reader retracts the printer, of terms and of programs
    ({name}`Geb.Kernel.resolve_printTerm`,
    {name}`Geb.Kernel.readForms_printProgram`)
  * Agreement proved, the loading proved: `resolve_eq` and
    `printTermOpt_eq` of
    `GebTests/Prototypes/FreeTopos/Agreement/Reader.lean`. Tested: that
    the reading of each form against the declarations it mentions, which
    the compiler runs (`bootstrap/support.geb`), gives the reader's
    bundle and the kernel's checker's verdict (`geb-compile agree`,
    `scripts/tests/test-support.sh`)
*
  * Elaboration of modules
  * Defined, with no theorem (`Geb/Prototypes/Kernel/Modules.lean`)
  * Agreement proved of the renaming, at the S-expressions the reader
    writes (`agree_renG` of
    `GebTests/Prototypes/Kernel/ModulesMirror.lean`), and of the naming
    of instances, the expansion of type abbreviations and the naming of
    uses (`instName_eq`, `expandAbbrs_eq`, `nameUses_eq` of
    `GebTests/Prototypes/Kernel/InstancesMirror.lean`), and of the
    declaration of names, the reading of exports and the emission of a
    form given the elaboration of its uses (`declareAll_mirrors`,
    `exportsOf_eq`, `emitForm_mirrors` of
    `GebTests/Prototypes/Kernel/StateMirror.lean`), and of the emission
    of a declaration's forms, the instances of declarations with type
    parameters and the elaboration of declarations without them, given
    the elaboration of their uses (`emitDecl_mirrors`,
    `instanceOf_mirrors`, `elabDeclAtom_mirrors` of
    `GebTests/Prototypes/Kernel/DeclMirror.lean`), and of the reading
    of imports, the renaming of atoms and the expansion of named
    telescopes (`importSpec_eq`, `substAtoms_eq`, `telescopeArgs_eq`,
    `expandTelescopesG_eq` of
    `GebTests/Prototypes/Kernel/ImportMirror.lean`), and of the
    elaboration of exports, of interfaces and, given the elaboration of
    their forms, of modules without parameters (`elabExport_mirrors`,
    `elabInterface_mirrors`, `elabModulePlain_mirrors` of
    `GebTests/Prototypes/Kernel/StepMirror.lean`), and of the binding of
    a template's parameters, its instances, the certificates an import
    supplies and, given the elaboration of its forms, its instance at
    opaque arguments (`bindParam_mirrors`, `instantiate_mirrors`,
    `certificates_eq`, `genericOf_eq_encOpt` of
    `GebTests/Prototypes/Kernel/ParamMirror.lean`), and, given the
    elaboration of the forms of the modules they elaborate, of imports
    and of modules (`elabImport_mirrors`, `elabModule_mirrors` of
    `GebTests/Prototypes/Kernel/TemplateMirror.lean`), and, given the
    elaboration of their uses, of declarations with type parameters and
    so of every declaration (`elabDeclNames_mirrors`, `elabDecl_mirrors`
    of `GebTests/Prototypes/Kernel/PolyMirror.lean`), and of a form and
    of a use of a declaration with type parameters at every depth of
    nesting (`elabStep_mirrors`, `elabAt_mirrors` of
    `GebTests/Prototypes/Kernel/ElabMirror.lean`), and of a program's
    forms and the result it encodes (`moduleCount_eq`,
    `elabForms_mirrors`, `expandModulesTree_eq`, `expandModules_eq` of
    `GebTests/Prototypes/Kernel/ExpandMirror.lean`); its names are held
    in the tries of `bootstrap/trie.geb`, which satisfy the laws of a
    finite map (`find_empty`, `find_put` of
    `GebTests/Prototypes/Kernel/TrieMirror.lean`). Tested against
    Lean's as well (`GebTests/Prototypes/Kernel/Modules.lean`)
*
  * Expansion and typing of the datatype language
  * Not defined: the programs written in Geb are their definition
  * Proved in the metalogic, of the programs' translations: the
    expansion's identity on kernel forms and the soundness of the
    typing
    ({ref "datatype-completion"}[The datatype language's completion]),
    the check of each development decided by Lean's evaluator. Tested:
    the agreement of the two compilers
    (`GebTests/Prototypes/Stage1.lean`), and that the typing of each form
    against the declarations it mentions, which the compiler runs
    (`bootstrap/stage1/expansion.geb`), is the typing the soundness is
    proved of (`geb-compile agree`, `scripts/tests/test-support.sh`)
*
  * Type checking and evaluation of the kernel
  * The denotation is the checker's result, by definition
    ({name}`Geb.Kernel.infer`). Proved: the evaluator is adequate to it
    ({name}`Geb.Kernel.Eval.fundamental`)
  * Agreement proved, of emitted Lean whose loading is not: `typeIn_eq`
    of `GebTests/Prototypes/CheckMirror.lean` and `eval_eq` of
    `GebTests/Prototypes/EvalMirror.lean`. Proved in the metalogic, of
    the programs' translations: weakening, substitution and the
    evaluator's fundamental lemma ({ref "goedel-t"}[Gödel's T])
*
  * Images
  * Proved: the reader of images retracts the writer, for a tree whose
    serialization has fewer than `2 ^ 64` bits
    ({name}`Geb.Kernel.readImage_writeImage`), and migration to an
    explicit kernel profile preserves the decoded tree
    ({name}`Geb.Kernel.readImage_migrateImage`). Tested: the word-level
    codec agrees with {name}`Geb.RoseTree.wire`
  * Agreement proved: `bootstrap/serialize.geb` writes the image
    {name}`Geb.Kernel.writeImage` writes of every tree whose
    serialization has fewer than `2 ^ 64` bits (`image_eq_of_lt` of
    `GebTests/Prototypes/Kernel/SerializeMirror.lean`). Tested against
    Lean's: `GebTests/Prototypes/Stage0.lean`
*
  * The Lean the compiler emits
  * Not defined: the backend is `bootstrap/stage1/lean.geb` alone
  * Proved for the metalogic's program: its loading gives each
    definition the Lean emitted from it as its denotation
    (`docs/rules/ci-and-workflow.md` § Loading modes). Tested for the
    compilers, the kernel's checker and evaluator and the proof runner:
    the fixed points and the comparison of the emitted Lean's bytes
    (`scripts/bootstrap.sh check`, `scripts/authoring.sh check`). Where
    a definition is bound to an acceleration, compiled code runs the
    function bound, which Lean's compiler does not check and a theorem
    proves equal to the definition: for the reduction by the environment
    machine, `machineRun_accel` of
    `GebTests/Prototypes/FreeTopos/Agreement/Conversion.lean`, and for
    the hash written in Geb, `blake3_accel` of
    `GebTests/Prototypes/Kernel/Blake3Mirror.lean`
*
  * The metalogic's checker, translation, prover and tactics
  * Proved: the checker's soundness
    ({name}`Geb.FreeTopos.Internal.valid_of_checkDev`) and the
    translation's ({name}`Geb.FreeTopos.Translation.translation_sound`)
  * Agreement proved, the loading proved: `checkDev_eq`, `program_eq`
    and `thm_eq` of `GebTests/Prototypes/FreeTopos/Agreement/`, and
    those of the prover and the tactics there
*
  * Proof documents
  * Not defined: the runner is `bootstrap/authoring.geb` alone
  * Tested: its reading of statements and scripts and its replay
    (`scripts/tests/test-authoring.sh`,
    `scripts/tests/test-proof-scripts.sh`,
    `scripts/tests/test-proof-cache.sh`). A replay checks a certificate
    by the checker of developments, whose agreement is proved; no
    theorem states that the formula it checks is the statement as
    written
*
  * Content identity
  * Proved: the migration and the linker
    ({name}`Geb.Kernel.Identity.migrate_link`,
    {name}`Geb.Kernel.Identity.migrate_idem`)
  * Tested against Lean's (`GebTests/Prototypes/Kernel/Identity.lean`)
*
  * Host execution
  * Trusted: Lean's compiler and runtime (the seed boundary)
  * Trusted likewise, the programs running as the Lean emitted from
    them or by the Lean evaluator
:::

### The sequence and its acceptance
%%%
tag := "authoring-sequence"
%%%

The table gives the acceptance conditions for the authoring language
and tools. The order of the remaining work on the Lean host is given in
{ref "downstream-authoring"}[A Geb library and its downstream application].
The source records its profile, names, comments, explicit references
in prose and proof scripts so that later tools can recover them.

The datatype language's completion establishes the basis for substantial
authoring. Programs declare their datatypes by `data`. A change to a source
listed in `bootstrap/datatype-soundness.manifest` changes the program
about which the soundness development states its theorem.

:::table +header
*
  * Step
  * Acceptance
*
  * Adopt the document reader and the formatter
  * `bootstrap/` formatted in one mechanical change with images and
    emitted Lean unchanged, as measured above; `geb-fmt --check` and the
    test of parinfer's fixed points in continuous integration
*
  * The authoring profile and the importer; the kernel's readers reading
    the profile and rejecting duplicate and ambiguous names
  * The retraction proved for the profile over S-expressions with
    comments at every layout; the bootstrap sources converted, with names
    and comments kept, compile to the same checked bundles; both readers
    read the profile, reject duplicates and accept every converted source
*
  * The strict encodings of RFC 9804: canonical, basic and advanced
  * The retraction proved for each over the same S-expressions with
    comments, their decorations as annotation forms; the bootstrap
    sources convert among the four syntaxes and compile to the same
    checked bundles
*
  * Modules with parameters, imports and export lists
  * The bootstrap sources, organized into modules with export lists and
    without the prefixes that avoided collisions, compile and pass their
    tests; a clash, an unresolved name and an import leaving a parameter
    unsupplied are rejected
*
  * Diagnostics naming the failing definition
  * A compile that fails names the stage that rejects the program and,
    where the stage determines one, the first failing definition, at its
    line and column in the source that holds it; it exits with a nonzero
    status and leaves an existing output in place
*
  * The `geb` language with Mike's Paredit
  * The pinned extensions pass the profile's fixture
*
  * Manifests with editions
  * The build and tests read the manifests of their programs, including
    the program whose typing's soundness is proved
*
  * A durable document with versioned profiles
  * Declaration and binder names, prose, examples, links and unknown
    optional fields survive reading, printing and conversion
*
  * Markup and conventions of comments
  * Comments are read as the recorded subset of Verso's markup, and a
    reference to a definition or to a Lean constant that resolves to
    nothing fails the check
*
  * The syntax of statements and proof scripts
  * A statement and its script are written in a Geb source and survive
    reading, printing and conversion; the prover written in Geb runs the
    script to a certificate, which the checker written in Geb accepts and
    which is kept with its statement, theory and profile, dependencies and
    format; a development is replayed from such sources with no Lean code
    of its own
*
  * `let*` and `cond`
  * The elaboration of modules, in Lean and in Geb, expands each to its
    nested `let` or `if`, so that the program whose soundness is proved
    reads neither; a program using them compiles to the bundle of the nested
    forms, and a declaration taking either name is rejected; `bootstrap/`
    converted in one mechanical change with images and emitted Lean
    unchanged, and `geb-fmt --check --chains` in continuous integration
*
  * The syntax of holes, the suspending checker of holes in programs and
    the display of their obligations
  * In a program of kernel forms, each hole displays its context and target,
    and a well-typed filling is accepted without capture; a program with an
    open hole is not reported as complete
*
  * Holes in proof scripts and the report of goals
  * In a proof script, each hole and each step that fails is reported at
    its place with its goal, a statement the document reads back; a theorem
    after it that cites its theorem is proved; a development with an open
    hole has no certificate
*
  * The cache of a development
  * A development proved with a cache and proved again is searched for no
    theorem; after a change of one script, for that theorem alone; after
    a theorem stated before the others, for none of them, their derivations
    checked; an unrelated definition inserted or changed leaves them
    taken; a changed transitive dependency triggers checking or search;
    and its certificate is that of a development proved without
    a cache
*
  * Documentation as literate pages
  * One Geb module renders prose, a checked example and a link through
    Verso; editing only its documentation leaves the core identity
    unchanged
*
  * The record of elaborated definitions
  * The regenerated record equals the committed one; taken up at the first
    program outside the compilers, `bootstrap/compiler.img` detecting a
    change of expansion for the compiler until then
*
  * The datatype language's completion
  * Every source of the datatype language retyped with datatype names as
    exact types, checked at every use, with representation and decoding
    written explicitly, generated recognizers and opaque type parameters,
    compiles and passes its tests; the soundness of the typing is proved
    with the prover in Geb
*
  * Hygienic elaboration, explicit assembly and patterns
  * Shadowing a primitive cannot alter generated operations; emitted names
    capture no definition; a program is assembled explicitly, from the
    sources its manifest names in the manifest's order, a linear extension
    of the order in which they depend on one another, with no scan of
    directories, and each name resolves, through the imports, to one
    definition of those sources, a name that resolves to none or to more
    than one being rejected
    ({ref "files-editions"}[Files, editions and the host boundary]); failures name
    a source occurrence and preserve existing outputs; a pattern writes the
    `&` its declaration writes, and a field written `_` is not bound;
    named fields retain their bindings even when unused
*
  * Polymorphic definitions
  * A module of lists and optional values generic in their element type
    is used at several types in one module with no import for each; a
    function of one module returns an optional value that another
    consumes with no export of an instance; a composition at two types is
    one definition; a definition inspecting the trees of a type parameter
    is rejected though nothing uses it; and the stage-0 compiler and the
    committed image reproduce themselves
*
  * Fillings of holes searched against specifications
  * Given a named hole and theorems of a proof document that name the
    definition holding it, `geb-author suggest` reports a filling only
    where the prover written in Geb proves those theorems about the
    filled program within the budget and their certificate replays. In
    a copy of `library/Optional.geb` whose bodies of `Optional.orElse`
    are `?present` and `?absent` and whose examples are removed, the
    theorems `or-else-some` and `or-else-none` of
    `library/Datatypes.proofs.geb` select `x` and `d`, and a filling
    returning `d` in both branches is not reported. Failure or
    exhaustion of the budget refutes nothing
    ({ref "search-synthesis"}[Search and synthesis])
:::

The sources are converted to the forms a step adds in one mechanical
change, as they are to `let*` and `cond` ({ref "modules"}[Modules]).

The first library supplies examples and specifications for the bounded
typed enumerator. Documentation hover and canonical document conversion
already consume the source. A content store, a general annotation attachment
operation, other editor protocols and solver adapters follow their respective
consumers. Geb-native refinement search follows the bootstrap.

Acceptance: a documented module survives conversion among the syntaxes
of RFC 9804 and the authoring profile, retaining names, comments,
examples, links and dependency resolution, and compiles to the same
checked core. A statement and its proof script survive the same conversion,
and the certificate is replayed from them. A documentation-only edit leaves
core identity unchanged.
Its documentation renders through Verso. The `geb` editor language with
Mike's Paredit preserves the parsed document. A typed hole displays its
context and target, accepts a well-typed filling without capture, and
prevents a remaining obligation from being reported as a completed
theorem. These conditions concern authoring; network storage and a second
runtime are independent of them.

## The logic
%%%
tag := "logic"
%%%

:::table +header
*
  * Part
  * State
*
  * Gödel's T: the judgment and its validity
  * Complete
*
  * Proofs about kernel programs, in the metalogic
  * Complete: the prelude's lists and labels, a structural recursion,
    the preservation of types by weakening and by substitution, the
    identity of the datatype language's expansion and the reader's
    inverse to the printer complete, and the admission of stronger
    checkers in the metalogic following the bootstrap
*
  * Metalogic: the rule set and its soundness
  * Complete: the rule set, its checker and their soundness in every
    model, and the model of Lean's types and functional relations, with
    a model from every topos with chosen structure and the data objects
*
  * Metalogic: the checker and prover in Geb
  * Complete: the checker, the translation, the prover, its tactics and
    the combinator prover written in Geb, each proved in Lean to agree
    with its Lean prototype
*
  * Acceptance
  * Met
:::

The metalogic's checker ({ref "metalogic-and-checker"}[The metalogic and
its checker]) is built by the parts below; Gödel's T supplies the
statements its proofs about kernel programs conclude
({ref "functional-relations"}[Functional relations and the checker of
Gödel's T]).

* The rule set and its soundness, in Lean, without `Classical.choice`,
  in the model of Lean types and in a model that is not Boolean.
* The checker in Geb, a fold over proof objects, compared with the
  Lean checker on valid and malformed certificates and proved in Lean
  to agree with it, its denotation at every development being the Lean
  checker's result.
* Proof construction in Geb, and proofs about Geb programs that
  exercise it, the compiler's components first, each in the metalogic
  about the programs' translations; and stronger checkers admitted by relative
  soundness proofs, each a translation of their certificates into the
  metalogic's derivations, proved in the metalogic. The rest of what the
  metalogic states, the richer definitions, the setoid language, the
  mathematics the libraries consume
   and the equivalence of the free topos with the rose-tree object and
   the free topos with a natural numbers object, is written in Geb
   after the bootstrap (the road map).

Acceptance: a theorem with hypotheses, a substitution, an induction and
a characteristic map check, certificates with altered binders, invalid
dependencies or false conclusions fail, and the checker written in Geb
is proved in Lean to agree with the Lean checker.

For Gödel's T, the judgment and its validity are constructed.
`Geb/Prototypes/Kernel/Subst.lean` weakens kernel terms and
substitutes for their innermost variable through one traversal
({name}`Geb.Kernel.trav`), and proves that both agree with the
denotation ({name}`Geb.Kernel.infer_wk`, {name}`Geb.Kernel.infer_subst`);
`bootstrap/subst.geb` is the same traversal written in Geb.
`Geb/Prototypes/GoedelT/Equations.lean` defines a sequent as a
context, a list of hypotheses and a conclusion, each an equation
between two kernel terms of a type, valid when both sides of the
conclusion have its type and their denotations agree at every value of
the context at which the hypotheses hold ({name}`Geb.GoedelT.Valid`),
and a theorem as a sequent without hypotheses valid in the global
environment a program loads ({name}`Geb.GoedelT.Thm.Valid`), in which
each of the program's definitions denotes its global
({name}`Geb.GoedelT.load_loaded`), since extending an environment keeps
every denotation ({name}`Geb.Kernel.infer_append`). A theorem is proved
in the metalogic about the programs' translations and carried back by
the translation's soundness
({ref "functional-relations"}[Functional relations and the checker of
Gödel's T]); a checker of certificates of Gödel's T and its prover,
written in Lean and in Geb, preceded the metalogic and were removed
once it replaced them.

The kernel's type checker written in Geb, `bootstrap/check.geb`, is
proved in Lean to agree with {name}`Geb.Kernel.infer`, and its
evaluator, `bootstrap/eval.geb`, with `Geb.Kernel.Eval.eval`, an
evaluator of kernel terms with fuel proved adequate to the
denotation by a logical relation in the manner of
{citet Tait1967}[]. The stage-1
compiler's Lean backend emits the program of the prelude, the reader,
the checker and the evaluator as Lean definitions, one for each of its
definitions, committed as `bootstrap/lean/GebMirror/Kernel.lean` and
compared with a fresh emission by `scripts/bootstrap.sh check`;
`GebTests/Prototypes/CheckMirror.lean` proves, following the mirror's
fold over a term with one lemma for each of the kernel's rules, that
the mirror's type of every term is the one
{name}`Geb.Kernel.infer` gives, and
`GebTests/Prototypes/EvalMirror.lean`, by recursion on fuel with one
lemma for each shape of term, that the mirror's evaluation is the
Lean evaluator's. The same adequacy is proved in the metalogic about
the programs written in Geb: in their translations, the relation is the
fold of the type tree into the subobject classifier, and its conclusion
a stable convergence, from some level of fuel on one value. Its
fundamental lemma, one theorem of the internal language proved by
induction on rose trees over all terms, states that a term to which
`check.geb` gives a type in a context evaluates, in an environment
related to the context and with definitions related to the types of the
globals, to a value related at that type.
`GebTests/Prototypes/FreeTopos/NormalizationBase.lean` holds the
vocabulary the proof rewrites by, `NormalizationConst.lean` the
convergence of the evaluator's folds, `NormalizationRel.lean` each
constant's relation at its type, and `Normalization.lean` the lemma,
each module proving its theorems after those of the one before it. The
developments are stored as certificates in `bootstrap/certificates/`,
and `GebTests/Prototypes/FreeTopos/Certified/Normalization.lean` states
that, one after another, they prove the lemma, a fact Lean's evaluator
decides. The labels of the kernel's constructors
and the primitives' indices are named by numeral abbreviations in
`bootstrap/prelude.geb` and by abbreviations in Lean,
`Geb.Kernel.Label` and `Geb.Kernel.Prim`, which
`GebTests/Prototypes/Stage0.lean` holds equal name for name.

The metalogic's checker is written in Geb in `bootstrap/free-topos/`, in
the datatype language, deciding as the Lean definitions it transcribes
decide: `base.geb` holds optional trees, truth values and lists;
`partial-horn.geb` the sorts, scope and substitution of partial Horn
terms, sequents, the checker of certificates
({name}`Geb.PartialHorn.check`) and the extension of a theory by
definitions; `theory.geb` the theory of an elementary topos with the
data objects; `infer.geb` the checker's inference of typings;
`language.geb` the Mitchell–Bénabou language's terms, their renaming
and substitution and their compilation to the combinators; and
`derivation.geb` the checker of the language's derivations and of
developments ({name}`Geb.FreeTopos.Internal.checkDev`). A value of a
Lean structure or inductive type is the node of its constructor's
position over its fields, and a term or a derivation is the node of its
label's or its rule's position over the node of the label's or the
rule's data, followed by its children.

`GebTests/Prototypes/FreeTopos/Agreement.lean` proves the checker
written in Geb equal to {name}`Geb.FreeTopos.Internal.checkDev`, and the
functions it is built from, the partial Horn checker of certificates,
the theory, the inference and the step of a development, each equal to
the Lean definition it transcribes. The
Lean the bootstrap compiler
emits from the program, `GebMirror.Metalogic`, is the denotation of each
of the program's definitions as {name}`Geb.Kernel.load` loads them,
checked by the kernel in the loading mode `proof`, and agrees
definition by definition with the Lean definitions it transcribes: each
fold of the program pairing a node's tree with its result is related to
a paramorphism of the tree it encodes, and the partial Horn logic, the
theory, the inference, the language and the checker of derivations and
developments each agree at every encoded input. At every development,
its constants, entries and declarations encoded, the loaded check gives
the encoding of the state the Lean checker gives, so the two accept the
same developments with the same results. In the loading mode `proof`, the
default, the proof depends on no axiom beyond `propext` and
`Quot.sound`; in the mode `native` it depends also on the axioms stating
the loading (`docs/rules/ci-and-workflow.md` § Loading modes). The
program is loaded a layer to a module, generated with the mirror by
`scripts/bootstrap.sh`, so a change to a layer's sources checks again
that layer, the layers after it, and the equality of the program's
exported definitions with their mirrors, and no other layer.

The translation of kernel programs into the Mitchell–Bénabou language is
written in Geb in `bootstrap/free-topos/translation.geb`, translating as
{name}`Geb.FreeTopos.Translation.term` translates, in one program with
the checker, the reader and the kernel's type checker, whose types of
the kernel's constants and primitives it shares.
`GebTests/Prototypes/FreeTopos/Agreement/Translation.lean` proves its
mirror equal to the Lean translation by the same method: the types, the
library, the numerals, whose base-two digits are the bijective
numeration's, the quoted trees, the kernel's constants and primitives,
and the translation of a term, each node's step related to the step of
the paramorphism {name}`Geb.RoseTree.para` of the term. At every
program, every translated program's definitions and every theorem of
Gödel's T, the loaded translation gives the encoding of the Lean
translation's result. In the loading mode `proof` the proof depends on no
axiom beyond `propext` and `Quot.sound`; in the mode `native` it depends
also on the axioms stating the loading.

The language's prover is written in Geb in
`bootstrap/free-topos/prove.geb`, in the same program, proving as
{name}`Geb.FreeTopos.Internal.byNorm` and the provers beside it prove:
the matching of patterns, the rewriting at a term's root by the
normalizer's rules, normalization innermost first, the reduction to a
depth through weak head normal forms, and the proofs of an equation by
normalization, by induction, by extensionality and by case analysis. A
rule of the normalizer is its encoding paired with a matching, which the
preparation of a theorem computes once from the theorem's left side.
`GebTests/Prototypes/FreeTopos/Agreement/Prove.lean` proves its
reductions, and `GebTests/Prototypes/FreeTopos/Agreement/Provers.lean`
its provers, equal to the Lean prover's by the same method: at encoded
arguments, rules related to the normalizer's and provers related to
Lean's, each of its entry points gives the encoding of the Lean
prover's certificate, a reduction of a derivation past a bound the step
of conversion that names it
({ref "conversion-continuation"}[Completing the checker with a step of
conversion]), so that the prover written in Geb constructs exactly the
certificates the Lean prover constructs. In the loading mode `proof` the
proof depends on no axiom
beyond `propext` and `Quot.sound`; in the mode `native` it depends also
on the axioms stating the loading.

The tactics the proofs about the compiler's components compose from the
prover are written in Geb in `bootstrap/free-topos/tactics.geb`, in the
same program, as {name}`Geb.FreeTopos.Tactics.byAuto` and the tactics
beside it compose them: proofs by reduction to a depth, by induction and
case analysis of lists, bitstrings, rose trees, coproducts and trees,
with hypotheses and their instances cut in as rewriting rules, by the
search of the hypotheses' instances and of the variables the sides are
stuck on, by rewriting under a conditional's mask, and by cases on the
constructor of a member of a datatype
({name}`Geb.FreeTopos.Tactics.byMemberCases`).
`GebTests/Prototypes/FreeTopos/Agreement/Tactics.lean` proves each of
their definitions, the functions of terms the search uses among them,
equal to the Lean definition it transcribes by the same method, at
encoded arguments, rules related to the normalizer's, provers related to
Lean's and provers from rules related to Lean's. In
the loading mode `proof` the proof depends on no axiom beyond `propext`
and `Quot.sound`; in the mode `native` it depends also on the axioms
stating the loading.

The combinator prover, which proves equations of the theory of an
elementary topos and certifies them for the checker of partial Horn
theories ({name}`Geb.FreeTopos.Prover.normalize` and the tactics beside
it), is written in Geb in `bootstrap/free-topos/combinator.geb`, in the
same program: the typing of terms by their canonical objects, the match
of a rule's side against a term up to canonical objects, rewriting at a
term's root and through associativity, normalization innermost first,
the proofs by normalization and by induction on the natural numbers
object and on list objects, and the library of derived equations. Its
state records typings and normal forms in association lists where the
Lean prover's records them in hash tables.
`GebTests/Prototypes/FreeTopos/Agreement/Combinator.lean` proves each of
its definitions equal to the Lean definition it transcribes by the same
method, at encoded arguments and related states, a list related to a
table when their lookups agree. In the loading mode `proof` the proof
depends on no axiom beyond `propext` and `Quot.sound`; in the mode
`native` it depends also on the axioms stating the loading.

### Gödel's T
%%%
tag := "goedel-t"
%%%

Gödel's T {citep Goedel1958}[] is the quantifier-free theory of the
primitive recursive functionals of finite type: its atomic formulas are
equations between terms of one type, and it has a rule of induction
({citet AvigadFeferman1998}[], Section 2.2). The equational theory of
the kernel's terms is a variant of it, called Gödel's T in this
chapter: the functionals are the kernel's terms, of the unit, product,
function, list and tree types, the rose trees with natural-number labels
standing in place of the natural numbers; and a formula is a sequent, an
equation under equational hypotheses, valid in the kernel's denotation.
Its theorems are proved in the metalogic: a kernel program is
interpreted soundly in the free topos by its translation into the
Mitchell–Bénabou language
({ref "functional-relations"}[Functional relations and the checker of Gödel's T]).

Its category of contexts under equational hypotheses is conjectured to
be a cartesian closed locos (the road map, after the bootstrap). Since
the kernel's types include no coproducts and no empty type, the
conjecture rests on constructing them from the others: the object of
two elements cut out of the trees by an equation; a coproduct cut out
of the product of that object, the tag, with the two summands, each
summand's hypotheses guarded by the conditional on the tag and the
component the tag does not select fixed at an element of its type,
which every kernel type has; and the empty object as the terminal object under the hypothesis
that two distinct leaves are equal. That these coproducts are disjoint
and stable under pullback is not proved.

Gödel's T states the following, and the metalogic proves it.

* Judgment: a context of kernel types, a list of equations as
  hypotheses, and an equation between kernel terms of a type; valid
  when both sides denote one value at every value of the context that
  satisfies the hypotheses ({name}`Geb.GoedelT.Valid`). Complete.
* Types and terms: the kernel's, of every type. Complete.
* Theorems: a sequent without hypotheses, valid in the global
  environment a program loads ({name}`Geb.GoedelT.Thm.Valid`), proved
  about the program's translation
  ({name}`Geb.FreeTopos.Translation.thm`,
  {name}`Geb.FreeTopos.Translation.thm_valid`). Complete.
* Proofs of the bootstrap, which exercise the metalogic's prover on the
  compiler's components, in order, about the components' translations:
  * lists and labels: the prelude's appending, addition's recursion
    equations and zero as a unit of addition, complete;
  * the recursion equations of a structural recursion, through the
    expansion of the datatype language, complete;
  * the type checker's preservation of types by weakening and by
    substitution, complete;
  * the identity of the datatype language's expansion on programs of
    kernel forms, complete;
  * the reader's inverse to the printer, complete: the reader and the
    printer written in Geb proved to agree with Lean's, which carries
    the Lean retraction across.
* After the bootstrap: equational theorems about programs, in the
  metalogic, and the admission of a stronger checker by the proof, in
  the metalogic, that a Geb program translates its certificates into the
  metalogic's derivations with the same conclusions, beside the
  metalogic's checker written in Geb, whose agreement with the Lean
  checker is proved. During the bootstrap that proposition is proved in
  Lean ({ref "metalogic-and-checker"}[The metalogic and its checker]).

The preservation of types by weakening is proved in the metalogic
(`GebTests/Prototypes/FreeTopos/Weakening.lean`): for every environment
`G`, contexts `c1`, `c0` and `c2` and term `t`,
`typeIn G (append c1 (append c0 c2)) (wkAt (length c1) (length c0) t)`
equals `typeIn G (append c1 c2) t`, weakening past a list of types, of
which weakening past one is the instance at a list of one, about the
translations of the prelude, the reader, the type checker and the
traversal of kernel terms, `bootstrap/subst.geb`, read from the image of
the program of `bootstrap/weakening-statement.manifest`. The two sides, as
functions of `G`, `c1`, `c0` and `c2`, are equal
by induction on rose trees with an
induction hypothesis ({name}`Geb.FreeTopos.Internal.roseIndHyp_sound`).
At a construction the label's bits are split, which decides every test
the traversal and the checker make on it. Where the label's case depends
on its children's types, the list of the children is split to their
number, with the induction hypothesis, which mentions the list,
reverted into an implication and introduced again in each case, and
instantiated at each child, at `c1` or, under an abstraction, at `c1`
extended by the abstraction's type. At a variable, a lookup lemma
relates the index moved past the inserted types to the index, by
induction on `c1` and, below it, on `c0`.

The sides are compared in weak normal form, which leaves the steps of
folds and the bodies of abstractions unreduced, so that the fold at a
child that is a variable does not unfold the checker; they are
rewritten by a development of lemmas. The conditionals are moved through
projections, applications and folds; the folds' first components rebuild
their trees and lists, whose lengths are the lengths of the lists they
come from, the traversal's at every function it applies at a variable,
which weakening and substitution instantiate; and the labels' arithmetic
gives the addition of one as the successor, the addition of a successor
on either side as the successor of the sum, the comparison of two
successors, iteration at a successor and the successor of a
predecessor, each by induction on bitstrings with case analysis of
their bits. The prover finds those proofs by
instantiating the induction hypothesis where its body occurs in a normal
form and splitting a variable the normal form is stuck on. At a label
it tries the language's rules and the definitions alone first, and the
lemmas after them, each matched by a matching of its left side prepared
once ({name}`Geb.FreeTopos.Internal.prepareRules`). The lemmas'
derivations have 60492 nodes and the theorem's 540159. The compiled
search (`scripts/certificates.sh`) finds the development in 9
seconds, and Lean's evaluator checks its certificate, with the program
read, in 57.

The preservation of types by substitution is proved in the metalogic
(`GebTests/Prototypes/FreeTopos/Substitution.lean`): for every
environment `G`, contexts `c1` and `c`, type `a` and terms `u` and `t`,
if `typeIn G c u` is `some a`, then
`typeIn G (append c1 c) (trav (substVar u) t (length c1))` equals
`typeIn G (append c1 (cons a c)) t`, of which the metalogic's `subst`
is the instance at the empty `c1`. The statement is an equation between
two functions of `G`, `c1`, `c`, `a` and `u` into the subobject
classifier, the implication of the equation by the typing and truth,
proved by induction on rose trees with an induction hypothesis as
weakening is. At each label the implication is introduced, and its
antecedent, in normal form, rewrites the substituted term's type; the
induction hypothesis's instances at the children are implications with
that antecedent, whose conclusions modus ponens cuts in. At the
substituted variable, the substituted term weakened past `c1` has in
the context of `c1` and `c` its type in `c`, by weakening past a list
below no part; the lookups before, at and past the substituted
variable's index are the lookup in the context with it, by induction on
`c1`, with lemmas on successors: a successor is not empty, the
predecessor, the double and the difference with one of a successor are
computed, and two successors are equal as their predecessors are. The
development, which contains the weakening proof, has 626085 nodes, of
which the lemmas substitution adds have 25434, and the theorem's
derivation 604928. The compiled search finds the development in 24
seconds, and Lean's evaluator checks its certificate in 124.

The identity of the datatype language's expansion on programs of kernel
forms is
proved in the metalogic (`GebTests/Prototypes/FreeTopos/Expansion.lean`):
for every list `es` of trees of which each is a kernel form,
`expandProgram es` is `some (node 0 es)`. A kernel expression is a tree
no list of which has a head that the reader names by the atom `case` or
`cata`, and a kernel form is a list of three trees whose head names
`def`, with a kernel expression as the third, `deftype` or `defnum`.
The predicates are folds written in Geb beside the statement, which is
an equation between masks: the conditionals on the predicate between
each side and `none`. The proof proceeds by equations of functions
under a mask: the expression's identity in every scope, by
induction on rose trees with an induction hypothesis, whose instances
at the children give, by induction on the children, an equation of the
lists of the two sides' functions; the identity of the expansion's step
at a form, which adds the form to the output and a type's alias to the
environment; the run over the forms, by induction on them; and the
program's, by the reversal of a reversal. The provers of
`GebTests/Prototypes/FreeTopos/TreeCases.lean` carry the proofs: a
compound test, such as whether a head names a keyword, is generalized
to a new tree variable and split by case analysis of trees, and a term
under a mask is rewritten by a hypothesis that holds under the mask's
test, the absorption lemma moving the rewriting into the branch the
test selects. The development has 668870 nodes. The compiled search
finds it in 15 seconds, and Lean's evaluator checks its certificate in
117.

### The metalogic
%%%
tag := "metalogic"
%%%

The metalogic is the free topos with the natural numbers, list and
rose-tree objects, presented at once and checked by one checker, which
is built by the method Gödel's T establishes: a checker defined,
proved sound in Lean and written again in Geb. This section states the
presentation, its relation to Gödel's T, and
the questions its form depended on, which were settled by constructing
and measuring.

#### The presentation
%%%
tag := "presentation"
%%%

State: complete, as the rule set of
{ref "rule-set-models"}[The rule set and its models].

A category is a presheaf on the walking parallel pair whose two objects
are the objects and the morphisms and whose two restrictions are the
domain and the codomain, a directed multigraph, with composition and
identities. A category with chosen finite limits and finite colimits,
exponentials, a subobject classifier and the data objects is then a
model of an essentially algebraic theory over that graph, one whose
operations are partial, the domain of each given by equations
{citep Freyd1972}[], and the free topos with the data objects is its
initial model. The theory has these operations:

* on objects: the terminal and initial objects, binary products and
  coproducts, the equalizer and the coequalizer of a parallel pair, the
  exponential, the subobject classifier, and the natural numbers, list
  and rose-tree objects, with any other data object that is built in for
  the cost of computing with it;
* on morphisms: identities, composition, and the universal morphisms of
  each object, its constructors and destructors: the projections and
  pairing, the injections and case analysis, the equalizer's inclusion
  and factorization, the coequalizer's projection and descent,
  evaluation and currying, truth and the characteristic map, and each
  data object's structure map and fold;
* axioms: the laws of a category and the equations of each universal
  property, those of the data objects stating that each is an initial
  algebra of its polynomial functor, through the notions of an algebra
  and of a morphism of algebras.

The axiomatization is the definition of an elementary topos, not a
Grothendieck topos, as a finitely complete and finitely cocomplete
category with exponentiation and a subobject classifier (Section 4.3 of
{citet Goldblatt1984}[]), the finite limits
given by the terminal object, binary products and equalizers, and the
finite colimits by the initial object, binary coproducts and
coequalizers. The finite colimits follow from the rest
{citep Pare1974}[] and are operations nonetheless, so that the bootstrap
does not construct them; their redundancy, an equivalence between the
two presentations, is proved in Geb after the bootstrap.
Each operation is then one universal property with its own name, and
the constructions composed from them, pullbacks and kernel pairs among
them, are definitions. The pullback of truth along a morphism into the
subobject classifier is the equalizer of that morphism and of truth
after the unique morphism to the terminal object, so the classifier's
axioms state that a monomorphism's factorization through that equalizer
is an isomorphism, and, as an equation with premises, that a morphism
along which a monomorphism is so a pullback is that monomorphism's
characteristic map.

That construction is established. Toposes with chosen structure, with
the functors that preserve it on the nose, are the models of an
essentially algebraic theory, whose monomorphisms are the morphisms
whose kernel pair's projections are isomorphisms; the theory's initial
model is the free strict topos, and it is bi-initial among toposes,
logical functors and natural isomorphisms, so it is the free topos
(Proposition 1.16, Definition 1.21 and Proposition 1.22 of
{citet ForssellLumsdaineSwan2026}[], whose toposes are regular
categories with power objects and a natural numbers object). The strict
initial model depends on the axiomatization: a topos defined as a
cartesian closed category with a subobject classifier gives another
strict initial model, equivalent to the first and not isomorphic to it
(their Caveat 1.5). Data objects added as operations change the strict
initial model in the same way, each new object isomorphic, not equal, to
the one the topos structure constructs.

Partial Horn logic presents such a theory syntactically. Its example
theories of directed graphs and of categories have exactly the sorts of
objects and arrows, with the domain, the codomain and the identity as
total operations and composition defined when the codomain of one arrow
equals the domain of the other (Examples 4, 5 and 13 of
{citet PalmgrenVickers2007}[]). A derivation proves that a term is
defined or that two terms are equal, and the closed terms that are
provably defined, taken modulo provable equality, are the initial model
(their Theorem 22), by a proof that uses no choice and is formalizable
in a constructive, predicative theory (their Section 1). That is the
architecture of the checker of Gödel's T: every term is a rose tree, the checker is a
fold over certificates whose conclusions are definedness and equality,
and the quotient is the equality the checker proves. Composition is
defined when the codomain of one morphism equals the domain of the
other, the equalizer's factorization when a
morphism equalizes the pair, and the characteristic map at a
monomorphism, a morphism whose kernel pair's projections are equal; each
condition is a premise of a rule, as the induction rules of Gödel's T
have premises, and not an argument of the term. The terms' identity
therefore does not depend on proofs, and no equation making proofs
irrelevant is needed. This presentation is fibered: the morphisms form
one sort, with their domains and codomains as operations. It is the form
chosen, since each of its definitions is one of that literature's.

Equality is a judgment at both sorts, so the quotient identifies objects
as well as morphisms. The equalizer of two morphisms equals the
equalizer of two morphisms provably equal to them, by congruence, and
must, since a term is replaced by an equal one inside every other; and
the premise of a composite's definedness is an equation between
objects. The objects of the strict initial model therefore have an
equality, which the notions of category theory invariant under
equivalence do not use: the strict categories are a technical device and
the 2-categories the objects of study (Caveat 1.5 of
{citet ForssellLumsdaineSwan2026}[]), and the bi-initiality of the free
strict topos is its invariant universal property.

The presentation may instead be indexed, the morphisms a family over
pairs of objects, as in quotient inductive-inductive types; Section 4.7
of {citet Kovacs2022}[] compares the two forms. The indexed form carries
a formation's conditions by transport, the conversion rule of
dependent type theory: a morphism with an equality between its domain
or its codomain and another object is a morphism with that object in
its place, the checker checking the equality first, and two terms that
differ only in their transports' certificates are equal. The conditions
that are not agreements of domains and codomains become such agreements
through diagonal instances. The equalizer of a morphism with itself is
that morphism's domain, so its inclusion has an inverse at every
morphism; the equalizer is functorial, a morphism `h` into the domain of
a pair `f`, `g` sending the equalizer of `f ∘ h` and `g ∘ h` into that of
`f` and `g`; and a morphism `h` with `f ∘ h = g ∘ h` factors through the
equalizer of `f` and `g` as the inverse at `f ∘ h`, transported along
the equality between the equalizer of `f ∘ h` with itself and that of
`f ∘ h` and `g ∘ h`, followed by the functorial map. The coequalizer is
dual, and the characteristic map is formed at every morphism as that of
its image. Transport is then the one former whose checking depends on an
equality. In the fibered form transport is the rule by which an equation
establishes a term's definedness, and no former. The quotient presheaf
polynomial functors of `Geb/Prototypes/QuotientPRA/` express neither
form: their free arities admit no condition between the arguments of a
term constructor, their initiality theorem requires term constructors
whose arguments are terms, and `no_uniform_transport` in
`Geb/Prototypes/QuotientPRA/Obstruction.lean` proves that transport is
not a constructor of fixed shape, since the restriction of a tree
rebuilds its root; composition is excluded by the same argument, the
domain of a composite being that of its first morphism. The checker
computes domains and codomains instead, as a fold cutting a subtype out
of rose trees, the form of the slice W-types' {name}`SlicePFunctor.W`.

The certificates' language is the combinators, the terms of the
fibered presentation, a program being extended by definitions of
objects, of morphisms and of equalities in place of the definitions of
kernel terms. The internal language of the topos, the Mitchell–Bénabou
language, the intuitionistic higher-order type theory of the section on
the metalogic and its checker, is written over them: its terms compile
into the combinators by their interpretation in a topos, as the
datatype language is expanded into the kernel, and its derivations bind variables where
the combinators compose projections (the section on the
Mitchell–Bénabou language). A development mixes the two, its theorems
of the language and its sequents of the combinators each citing the
others.

The kernel remains the language of computation, since the free topos
has arrows that no System T term defines. The kernel's terms denote
arrows of the cartesian closed category with the data objects, and they
enter the presentation by their translation into the Mitchell–Bénabou
language, whose compilation into the combinators follows the
translation between λ-terms and the morphisms of a free cartesian
closed category that the Categorical Abstract Machine compiles by
{citep CousineauCurienMauny1987}[]
({ref "functional-relations"}[Functional relations and the checker of
Gödel's
T]).

The theory, its axioms and the certificates of its derivations are
finite syntax, rose trees, and so data of the metalogic: the checker is
a kernel program on them, and that a certificate derives a judgment is
an equation about that program, as in Gödel's T. The categorical
form of that internalization is the initial internal model: every
finitely presented essentially algebraic theory has an initial internal
model in every arithmetic universe (Theorem 3.22 of
{citet ForssellLumsdaineSwan2026}[], who attribute its only full proof
to an unpublished manuscript of Maietti), and a topos with a natural
numbers object is an arithmetic universe, so the free topos contains an
internal free topos, the object of its own syntax. That the checker is
sound, every certificate it accepts valid, is not provable in the
metalogic of that internal syntax (the section on the metalogic and its
checker).

The soundness proof interprets objects as Lean types, and the subobject
classifier of Lean's types is `Prop`: `Utilities/TypesClassifier.lean` in
the `geb-lean/` subdirectory of the experimental repository constructs
`ULift Prop` as a classifier of `Type u`, the characteristic map of a
monomorphism holding at the points of its image, and compares it with
the classifier of presheaves on the terminal category, whose sieves on
the one object are propositions. Its pullback property is proved through
mathlib's `Limits.Types.isPullback_iff`, which depends on
`Classical.choice`: the pullback's factorization is a function from the
image of a monomorphism back to its domain, which is unique choice, and
Lean's propositions do not eliminate into its types. With morphisms
interpreted as Lean functions, the presentation's isomorphism between a
monomorphism and the pullback of truth along its characteristic map
needs that function. With morphisms interpreted as functional relations,
total and single-valued relations valued in `Prop`, it is a relation
and needs no choice; those are the arrows of the free topos that
{citet LambekScott1980}[] construct from a type theory without a
description operator (their Definition 4.3). The Mitchell–Bénabou
language needs neither when it has no description operator, since its
terms are λ-terms, interpreted as Lean functions.

Two presentations in the experimental repository bear on the rule set.
`FreeToposBT.lean` presents a free topos by combinators whose equations
the terminal object satisfies as a subobject classifier (the section on
prior art in the repositories). The axioms above exclude that model:
with the terminal object as the subobject classifier, the pullback of
truth along the characteristic map of the monomorphism from the initial
object to the terminal object is the terminal object, so the isomorphism
would identify the two. `src/LanguageDef/ProgFinSet.idr` in `geb-idris/`
defines the objects, morphisms and equalities of finite sets
inductive-inductively, with equalizers and coequalizers of arbitrary
morphisms, factorizations that take proofs of their conditions,
equations making those proofs irrelevant, and a classifier of equalizer
inclusions, which avoids the condition of monicity since every
monomorphism of a topos is an equalizer; it is the nearest prior
presentation, in the Boolean case.

#### Definitions

State: complete for one sort in `Geb/Prototypes/Definition/`, and for
the partial Horn theory, in its models
({ref "definitional-extensions"}[Definitional extensions and shared
certificates]).

A term with references to definitions is checked and interpreted in an
environment of definitions, each an object or a morphism over the
definitions before it; the unfolding replaces each reference by its
definition, from the syntax with references to the syntax without; and
a theorem proved in Lean states that the interpretation of every term is
that of its unfolding.
The unfolding is not run but on small tests; checking and evaluation
use the definitions. The definition of a definition is the structure
the unfolding theorem is stated over. For one sort it is constructed in
`Geb/Prototypes/Definition/`. A new operation's body is a term of the
free monad of the signature it extends, and the interpretation of a
term with new operations, each read as its body, is the interpretation
of its unfolding ({name}`Geb.Definition.eval_expandOps`), which is the
theorem above for one sort. Derived operations present, over the sum of
a signature with the new operations, the equations stating that each new
operation equals its body
({name}`Geb.Definition.Presentation.ofDerived`); the unfolding
({name}`Geb.Definition.Presentation.unfoldOps`), a morphism of free
monads, coequalizes the two endpoints of those equations' witnesses,
the inclusion of the terms without new operations being its section;
and the criteria of eliminability and non-creativity {citep Suppes1957}[]
are theorems ({name}`Geb.Definition.Presentation.cls_inlTerm_unfoldOps`,
{name}`Geb.Definition.Presentation.eq_of_cls_inlTerm_eq`), the models of
the extension being the algebras of the signature it extends
({name}`Geb.Definition.Presentation.modelEquiv`). The form chosen is
this monadic one: definitions, from new operations to terms of a
signature, extend to a morphism of free monads from the extended
signature to the signature, which is the unfolding, and the defining
equations make it inverse to the inclusion of the signature's terms. The
definitional extension ({ref "definitional-extensions"}[Definitional
extensions and shared certificates]) carries that
structure to the partial Horn theory of
two sorts, a defined operation being defined where its body is and equal
to it there, iterated, so that a definition refers to earlier ones; a
theorem of a development is cited by its sequent, not unfolded into its
certificate. In Gödel's T each of a loaded program's definitions
denotes its global ({name}`Geb.GoedelT.load_loaded`); no theorem yet
unfolds every reference of a kernel term. The families of definitions of
`Geb/Prototypes/Definition/` and their linking form the Kleisli category
of the free monad of the signature, linking associative and the
variables its units ({name}`Geb.Definition.link_assoc`,
{name}`Geb.Definition.link_pure`, {name}`Geb.Definition.pure_link`),
the free monad's own laws being Cslib's.

#### The constructions and the choices

The questions are of two kinds. The first are constructions, each of
which is established by carrying it out:

* the rule set, the axioms of each operation above as partial Horn
  sequents with the rules of partial Horn logic, checked against its
  specification: its models are the elementary toposes with chosen
  structure and the data objects, which the literature establishes for
  some such rule set and not for this one ({ref "rule-set-models"}[The rule set and its models]);
* the model in Lean, with morphisms as functional relations: whether
  the universal property of every operation, the exponential's among
  them, holds there without `Classical.choice`, and so whether the rule
  set is sound in it ({ref "functional-relations"}[Functional relations
  and the checker of Gödel's T]);
* the definitional extension of a partial Horn theory in the monadic
  form, iterated: whether unfolding preserves the judgments of
  definedness and equality, so that certificates unfold as well as
  terms, and its unfolding theorem
  ({ref "definitional-extensions"}[Definitional extensions and shared
  certificates]).

The second are choices between options each of which is known to be
constructible:

* whether the Mitchell–Bénabou language is written during the bootstrap
  or after it ({ref "when-mb-written"}[When the Mitchell–Bénabou language is written]);
* whether Gödel's T keeps a checker and prover of its
  own, or its equations are proved in the metalogic through the
  translation of kernel terms, which depends on how the kernel's
  denotations, which are functions, relate to the model's morphisms,
  which are functional relations
  ({ref "functional-relations"}[Functional relations and the checker of
  Gödel's T]).

The rule set and its models precede the other two constructions, which
are independent of each other; the choices follow them. Each is
complete.

#### The rule set and its models
%%%
tag := "rule-set-models"
%%%

State: complete, with its converse.

The rule set's models are established in both directions. The rule set is
{name}`Geb.FreeTopos.theory`, a partial Horn theory whose sorts are the
objects and the arrows, and its certificates are rose trees that
{name}`Geb.PartialHorn.check` checks, sound in every model of the theory
({name}`Geb.PartialHorn.check_sound`). The category of a model
({name}`Geb.FreeTopos.ToposModel.Cat`) is an elementary topos as the
repository's class states it
({name}`Geb.FreeTopos.ToposModel.elementaryTopos`), and its data objects
have the universal properties of the natural numbers object, of list
objects and of the initial algebra of rose trees
({name}`Geb.FreeTopos.ToposModel.natRec_uniq`,
{name}`Geb.FreeTopos.ToposModel.listRec_uniq`,
{name}`Geb.FreeTopos.ToposModel.roseRec_uniq`). The construction of the
category and of its universal morphisms uses no axiom beyond
`propext` and `Quot.sound`; only the packaging as mathlib's structures,
whose limit cones and pullbacks do, uses `Classical.choice`. The
converse, a model of the theory from a topos with chosen structure and
the data objects ({name}`Geb.FreeTopos.ChosenTopos.isModel`), is made
with the model of functional relations
({ref "functional-relations"}[Functional relations and the checker of
Gödel's
T]). A model's
operations
({name}`Geb.PartialHorn.Model`) are partial functions whose domains of
definition are propositions, as mathlib's `Part` states them, so that a
model need not decide where an operation is defined: neither the
converse nor the model of functional relations is confined to a topos
whose
objects have decidable equality.

#### When the Mitchell–Bénabou language is written
%%%
tag := "when-mb-written"
%%%

State: complete; the Mitchell–Bénabou language is written during the
bootstrap.

The choice is made by measurement. Once the rule set's models are
established, the theorems proved in Gödel's T about the prelude's
appending and the labels' addition are proved again in the combinators,
and the two are compared on the size of their certificates and the time
to check them, and on how they read.
Programs remain kernel terms, so the choice does not change the speed
of the compiler, only that of checking the development written in the
combinators, whose certificates bind no variables and are the larger
for it. The Mitchell–Bénabou language is deferred while checking stays
within a small multiple of the time of Gödel's T and the proofs read as
their mathematics rather than as the arrangement of projections,
pairings and curryings. When either fails, it is written at the
earliest point at which it can be, once the rule set's models are
established, since its interpretation needs every operation of the
topos and neither the model of functional relations nor the definitional
extension. It is written as a logic of its own, with a
checker of its own. Its judgments state that hypotheses entail a
formula, a term of the subobject classifier's type, an equation being
the formula of equality; its certificates name its rules, as the
certificates of Gödel's T do, and the checker computes each
substitution, so that a certificate has the size of one of Gödel's T
rather than of the
combinators'. The checker is proved sound in Lean against the language's
interpretation in the free topos, and the language, with its citations
of the combinators' certificates, is proved complete for it. A user of
the language then proves theorems about its constructions in the
language they are written in, and the compilation states what each
construction means in the object language. Its terms
refer to the definitions made in the combinators before it, so that the
development continues in it without rewriting them.

The measurement is made. A prover prototyped in Lean computes
certificates of the combinators: it types a term by the axioms that
compute domains and codomains, proving each fact about a subterm once as
a lemma of the development that later certificates cite; it rewrites by
the axioms and a library of derived equations, which it proves itself,
matching objects by canonical form; and it proves an equation between
arrows from a natural numbers or list object by the uniqueness of
recursion, and one from a list object with a parameter by that of the
curryings ({name}`Geb.FreeTopos.Prover.normalize`,
{name}`Geb.FreeTopos.Prover.byListParamInduction`). A development
checks when each certificate proves its sequent with those before it as
theorems, and its sequents then hold in every model
({name}`Geb.PartialHorn.checkDevelopment_sound`). The seven theorems,
appending and addition defined by recursion into exponentials, are
proved so in `GebTests/Prototypes/FreeTopos/Benchmark.lean`. Checked by
the Lean checkers, the certificates of Gödel's T have from 22
to 1315 nodes and check in 29 milliseconds; the combinators' have from
4938 to 798736, from 70 to 1376 times as many, and check in 17 seconds.
Neither criterion holds. Checking takes several hundred times the
time of Gödel's T, and the statements, the definitions and the steps an
induction names are arrangements of projections, pairings and
curryings. The associativity of appending, `(append (append xs ys) zs)`
equal to `(append xs (append ys zs))` in Gödel's T, equates the arrows

```
comp append (pair (comp append (pair (fst L P) (comp (fst L L) (snd L P))))
  (comp (snd L L) (snd L P)))
comp append (pair (fst L P) (comp append (snd L P)))
```

The two failures have different causes. Of the combinators'
certificates' nodes, 89 in 100 are the terms that instances of axioms
and theorems repeat in full, the expansions of appending and addition
among them. The Mitchell–Bénabou language compiles to the same
certificates, so it answers how the development reads and not how long
it takes to check. The definitional extension, by which a certificate
names
a definition rather than repeating its expansion, bears on the size;
and a checker that infers definedness and canonical objects, as the
checker of Gödel's T infers the types of kernel terms, proved sound in Lean,
bears on the facts the certificates prove besides.

#### Definitional extensions and shared certificates
%%%
tag := "definitional-extensions"
%%%

State: complete for the models; the unfolding of certificates is ready.

The definitional extension is made for the models, where the checker
needs
it. A definition names a term of the signature in the variables of a
context, each of which occurs in it; the extension by it adds an
operation, defined where the body is and equal to it there, and defined
only there. A model of the theory expands to a model of the extension,
the operation read as the body's value, and the value of a well-sorted
term in the expansion is the value of its unfolding
({name}`Geb.PartialHorn.eval_expand_unfold`), which is eliminability; a
sequent of the signature valid in every model of the extension is valid
in every model of the theory ({name}`Geb.PartialHorn.valid_of_valid_extendAll`),
which is non-creativity. Definitions iterate, each over the signature
the earlier ones extend ({name}`Geb.PartialHorn.valid_unfoldAll`). A
certificate is checked in the extension, citing a definition by its
axioms, and the unfolding of every sequent a checked development proves
holds in every model of the theory
({name}`Geb.PartialHorn.checkDevelopment_extendAll_sound`), so no
certificate is unfolded. The unfolding of certificates into the theory
without definitions, which a checker of that theory alone would need, is
not constructed. The requirement that every argument occur in the body
keeps the strictness of an application: its unfolding, the body with
the arguments substituted, is defined only where each argument is.

The measurement is repeated with definitions. Appending, addition and
the curried cases of their recursions are definitions; the recursions'
computation equations are proved by unfolding them, and the theorems
with the recursions folded (`GebTests/Prototypes/FreeTopos/Benchmark.lean`).
The certificates have from 4245 to 395728 nodes, from 47 to 799 times
those of Gödel's T, and 536226 in all against 1007453 without
definitions. The
checker's environment of theorems is indexed by arrays, since the
certificates cite earlier theorems 35786 times; the development checks
in 16 seconds, 19 by lists. Of the certificates' nodes, 78 in 100 are
still terms that instances repeat, now the normal forms of the arrows
the rewriting steps pass through, arrangements of projections and
pairings rather than expansions of definitions. Neither the definitions
nor the Mitchell–Bénabou language reduce these: a certificate that
cites each term once from a table of shared terms, and a checker that
infers definedness and canonical objects, do.

Both are made. A store holds the terms of a development, each node a
label and its children's indices, and a shared certificate cites a term
by its index, so that two terms are equal when their indices are and an
instance of an axiom is verified by matching the axiom's sides against
the store ({name}`Geb.PartialHorn.checkShared_sound`). The checker of
the topos theory infers the typing of the store's terms in each scope,
whether a term is defined and the canonical forms of an object or of an
arrow's domain and codomain, by the rules the prover's typing follows,
read off the axioms and checked where used; a certificate cites the
definedness of a term so typed, and the equation of two objects of one
canonical form, by two rules of the checker's oracle
({name}`Geb.FreeTopos.infers_sound`,
{name}`Geb.FreeTopos.checkTopos_sound`). The prover emits those rules in
place of its typing lemmas. The benchmark's development, the library
included, then has 739 sequents whose certificates have 20160 nodes over
a store of 1551, against 1007453 nodes at the first measurement; the
theorems' certificates, with the recursions' computation lemmas, have
from 7 to 30 times as many nodes as those of Gödel's T, 18754 against
2071, and the development checks in 0.9 seconds against 29 milliseconds
for Gödel's T.

The shared certificates are checked by a Lean checker of their own,
proved sound there, and the developments of the language cite
certificates in the plain form. In Geb the shared checker is not written
again with a proof of its agreement: it is a candidate for admission
beside the checker written in Geb, by unsharing, a translation that
spells out each index as the term it denotes and replaces each rule of
the oracle by the typing lemmas the prover emits without it (the
section on the metalogic and its checker).

#### The Mitchell–Bénabou language
%%%
tag := "mb-language"
%%%

State: complete, and its own term model follows the bootstrap.

##### Terms, compilation and definitions

State: complete.

The Mitchell–Bénabou language is written after the definitional
extension,
with definitions of its own. Its terms are those of the typed λ-calculus
with products whose types are object terms of the combinators, built
from object variables by the terminal object, products, the initial
object, coproducts, exponentials, the subobject classifier and the data
objects; its other constants are
the folds of the data objects, primitive arrows of the combinators,
each named by an index with the domain and codomain the checker's
inference confirms, and the definitions
({name}`Geb.FreeTopos.Internal.Term`). A term is typed and compiled to
an arrow of the combinators in one pass, a variable to a projection, an
abstraction to a currying and an application to evaluation after a
pairing, as the categorical abstract machine compiles them
({name}`Geb.FreeTopos.Internal.compile`). A definition names a term in
term and object parameters and compiles to a definition of the
combinators, the arrow of its body from the product of its parameters'
types; its application compiles to that definition's operation after
the tuple of its arguments.

A theorem in Lean states that compiling a term and then unfolding the
combinators' definitions agrees with unfolding the language's
definitions and then compiling: in every model of the theory extended
by the combinators' definitions, the unfolded term has the term's type
and an arrow of the same value
({name}`Geb.FreeTopos.Internal.compile_unfold_of_ok`). They are not the
same term. Unfolding in the language substitutes the arguments for the
parameters, where the compiled application composes the definition's
arrow with the tuple of the arguments; the proof meets the two by the
lemma that substitution is composition
({name}`Geb.FreeTopos.Internal.compile_subst`), which rests on the
naturality of the compilation
({name}`Geb.FreeTopos.Internal.compile_comp`), whose case of abstraction
is the naturality of currying, derived from the axioms of exponentials
({name}`Geb.FreeTopos.curry_comp`). The compiled arrows are well sorted
({name}`Geb.FreeTopos.Internal.compile_sortOf`), so that by eliminability
the theorem carries to the definition-free arrows: in every model of the
theory, the unfoldings of the combinators' definitions in the two arrows
have one value ({name}`Geb.FreeTopos.Internal.valid_unfoldAll_compile`).
That the unfolded term compiles is itself the theorem in the one-point
model, the terminal model, in which every operation is defined and every
axiom holds ({name}`Geb.PartialHorn.isModel_point`).

The benchmark's theorems are stated in the language, appending and
addition defined in it by folds into exponentials, and each equation
compiled over the product of its variables' types, a single variable's
type standing for itself. The prover proves the compiled sequents
unchanged: by unfolding the definitions and normalizing, by induction
through the uniqueness of recursion, and by rewriting with an earlier
theorem, the start of the induction for associativity itself compiled
from the language (`GebTests/Prototypes/FreeTopos/InternalBenchmark.lean`).
The development, the library included, has 767 sequents whose
certificates have 20785 nodes over a store of 1578; the theorems and the
lemmas proved for them have 19379 nodes, against 18754 in the
combinators and 2071 in Gödel's T, and the development
takes 1.65 times as long to check as the combinators'. The difference is
in the definitions' granularity: appending and addition are each one
definition, whose unfolding exposes the whole of its recursion's start
and step, where the combinators' benchmark defines the start, the step,
the recursion and the operation separately. Defined in the language as
the combinators' benchmark defines them, they compile to definitions of
the combinators with which that benchmark's proofs apply unchanged, and
the development takes 1.07 times as long to check as the combinators',
with 20290 nodes against 18754. Each statement equates
applications of the language's definitions to its variables, as those
of Gödel's T do, where the combinators equate arrangements of projections and
pairings; the variables are de Bruijn indices, and the proofs are the
combinators' tactics.

Renaming and substitution of the language's terms obey the laws of a
monad of terms over variables, as well-scoped λ-terms form a relative
monad on the finite sets ({citet AltenkirchChapmanUustalu2015}[],
Example 2.1): renaming preserves composites and identities, and
substitution has the variable as its unit on either side and is
associative ({name}`Geb.FreeTopos.Internal.Term.rename_rename`,
{name}`Geb.FreeTopos.Internal.Term.subst_id`,
{name}`Geb.FreeTopos.Internal.Term.subst_subst`). The laws of identity
hold of every term that compiles
({name}`Geb.FreeTopos.Internal.Term.rename_id_of_compile`,
{name}`Geb.FreeTopos.Internal.Term.subst_id_of_compile`): renaming and
substitution rebuild a variable as a leaf, and the variables of a term
that compiles are leaves
({name}`Geb.FreeTopos.Internal.Term.varLeaves_of_compile`). The
language's definitions unfold by this substitution. The combinators'
substitution for their object variables obeys the same unit laws and
associativity ({name}`Geb.FreeTopos.subst_x`,
{name}`Geb.FreeTopos.subst_vars`, {name}`Geb.FreeTopos.subst_subst`),
its law of identity stated of terms in scope. A variable is the node of
label zero over the leaf of its index, and a node of label zero over a
child that is not a leaf is no term: it has no sort, no value and no
variable in scope, and it is no type, so that no children of an index
are admitted only to be ignored.

##### Soundness and completeness

The language's derivations are checked by a checker of their own rather
than translated to certificates of the combinators, whose sizes a
translation would inherit. The language is then established twice
over: sound, every theorem it proves holding in every model of the
theory, and complete, whatever holds in every model being provable in it
and every object and arrow of the free topos named by it. Two
formulations as different as the language's typing and logical rules
over λ-terms and the axioms of an elementary topos, agreeing on what is
definable and provable, are evidence for each other, and the partial
Horn presentation is itself related to mathlib's elementary toposes by
{ref "rule-set-models"}[The rule set and its models].

The two presentations mix. In the Mitchell–Bénabou language of a topos
every object is a type and every arrow applies to terms
({citet MacLaneMoerdijk1992}[], Section VI.5); the language here is the
fragment its type formers generate, and its compilation interprets that
fragment. {ref "mb-types-mixing-completeness"}[Types built in, mixing
and completeness] widens it in one direction. A derivation
cites a certificate of the combinators for an equation whose compiled
sequent the certificate proves, and a certificate cites a theorem of the
language by the sequent it compiles to; and a development declares
constants of the combinators, objects that become types and arrows that
the language applies, each confirmed by the checker's inference or by a
certificate of its definedness, so that every object and arrow of the
free topos is named in the language. The other direction, the
language's terms inside the combinators' terms, follows the bootstrap
(the road map), since the language is the one in which programs and
proofs are written.

Completeness then follows from the partial Horn logic's. The values of
the theory's term model in a context under hypotheses
({name}`Geb.PartialHorn.TermModel.termModel`) are the terms of a sort
provably defined there, modulo provable equality; it is a model of
every theory whose axioms are in scope and equate terms of one sort,
and in it, at the context's variables, an equation holds exactly when
it is proved ({citet Kawase2024}[], Section 6.3, whose finitary case is
{citet PalmgrenVickers2007}[]'s). A sequent of the language that holds
in every model compiles to a sequent of the combinators that holds in
every model, which a certificate therefore proves, and the language
cites the certificate. A combinator translates into the
language as its declared constant, and the round trips of the
compilation are provably the identity by certificates. The language's
own term model, the topos of its types with predicates and its provably
functional relations as {citet LambekScott1980}[] construct the free
topos from a type theory, proves its rules complete without citations;
it follows the bootstrap (the road map), and the model of functional
relations is the same construction over Lean's propositions in place of
the language's provability. Its parts are the checker with equations as
its formulas and induction as the uniqueness of recursion, measured
against the certificates of Gödel's T; the logical rules, whose soundness
needs the internal Heyting algebra of the subobject classifier;
comprehension and description; and the types built in, the mixing of the
two presentations and the completeness theorems. Each is complete.

##### Equations
%%%
tag := "mb-equations"
%%%

State: complete.

A derivation is a rose tree of rules ({name}`Geb.FreeTopos.Internal.Rule`).
A rewriting derivation transforms a given term: congruence into each
child of a node, each in its own context, β, the components of a pair,
the η of pairs and of the terminal type, the unfolding of a definition,
the computation of the folds at zero, a successor, the empty list and a
construction, and an instance of an earlier theorem in either direction.
An equation is proved by rewriting both sides to one term, or by
induction on the innermost variable of the natural numbers or of a list
type: both sides agree at the start, and each is, at a successor or a
construction, a given step of their type applied to its own value. The
rewriting takes its terms from the term it rewrites, so that a
derivation names no term but the steps of its inductions and the
instances of the theorems it cites, and the checker computes every
substitution ({name}`Geb.FreeTopos.Internal.check`). The checker is
proved sound: every theorem of a development that checks is valid in
every model of the theory extended by the combinators' definitions, and,
with every definition unfolded, in every model of the theory
({name}`Geb.FreeTopos.Internal.valid_unfoldAll_of_checkDev`). The
induction rules are sound by the uniqueness of the folds with a
parameter, which every natural numbers object of a cartesian closed
category has ({citet EscardoSimpson2025}[], Proposition 2.3), derived in
Lean from the theory's uniqueness of the folds without one by currying
the parameter ({name}`Geb.FreeTopos.natRec_param_unique`,
{name}`Geb.FreeTopos.listRec_param_unique`). A prover prototyped in Lean
derives the benchmark's seven theorems, which the checker checks
(`GebTests/Prototypes/FreeTopos/InternalDerivation.lean`). The
derivations have 169 nodes, the terms they name counted, against 2071
in the certificates of Gödel's T and 18754 in the combinators',
and check in 2.4 milliseconds, where the combinators' development of the
same theorems, the lemmas it proves for them included, checks in about
0.9 seconds.

##### Logical rules
%%%
tag := "mb-logical-rules"
%%%

State: complete.

The logical rules make a judgment a formula in a context under
hypotheses, formulas in the same context, and its meaning external: it
holds when, in every environment of arrows of the context's types in
which the hypotheses are true, the formula is true
({name}`Geb.FreeTopos.Internal.FmSound`). Rewriting gains the equations
among the hypotheses, and proof gains a hypothesis, the cut, the proof
of a formula before or after a rewriting, the equality of two formulas
that entail each other, the equality of two functions whose
applications to a new variable are equal, the application of an earlier
theorem with its hypotheses' instances proved, and induction on the
innermost variable under the induction hypothesis. These are the basic
axioms and rules of a local set theory ({citet RuizHernandezSolorzano2021}[],
Section 3.2), with the extensionality of every exponential in place of
that of power types, and with induction; the connectives are defined
from equality as that theory defines them, truth as an equation of the
terminal type's element with itself, a conjunction as the equality of
the pair of its formulas with the pair of truths, an implication as the
equality of the conjunction with the antecedent, a universal
quantification as the equality of the abstraction of its formula with
the abstraction of truth, and falsity as the universal quantification of
every formula. The soundness of propositional extensionality is the
uniqueness of the characteristic map of a subobject
({name}`Geb.FreeTopos.omega_ext`), and that of induction under the
hypothesis is induction on subobjects: a formula over the product of the
other variables' object with the natural numbers or a list object that
is true at the start and, on its pullback of truth, at a successor or a
construction is true ({name}`Geb.FreeTopos.truth_of_natInd`,
{name}`Geb.FreeTopos.truth_of_listInd`), by the existence and uniqueness
of the folds with a parameter
({name}`Geb.FreeTopos.natRec_param_exists`). The checker with these rules
is proved sound as before ({name}`Geb.FreeTopos.Internal.check_sound`),
with no axiom but propositional extensionality and the soundness of
quotients. The introduction and elimination rules of the connectives
are derived as theorems with hypotheses, and the left unit of addition
and the right unit of appending are proved again by induction under the
hypothesis, which the prover normalizes, cuts in and rewrites by
(`GebTests/Prototypes/FreeTopos/InternalLogic.lean`). The derivations
have 568 nodes, the terms they name counted, and check in 5.6
milliseconds; the two inductions under the hypothesis have 48 and 52
nodes, where the same equations by the uniqueness of recursion have 25
and 29.

##### Connectives, comprehension and description
%%%
tag := "mb-connectives"
%%%

State: complete.

The connectives are definitions of the language in a library, placed at
an index among a development's definitions and their rules at an index
among its theorems, with unique existence among them
(`Geb/Prototypes/FreeTopos/Internal/Logic.lean`). Their meaning in every
model is derived from the equalities that define them: the conditions
of the Kripke–Joyal semantics ({citet MacLaneMoerdijk1992}[], Section
VI.6), stated of the arrows the formulas compile to, a conjunction
holding when both its formulas do, an implication when its consequent
is true after every arrow after which its antecedent is, a universal
quantification when its predicate is true at the generic element, and an
existential quantification that holds making true every formula true
after each arrow at whose pairing with an element the predicate is true
({name}`Geb.FreeTopos.Internal.holds_ex_elim`). Comprehension needs no
syntax of its own: the comprehension of a formula over a type is its
abstraction, membership is application, the comprehension axiom is β,
and the subobject a formula names is its pullback of truth. Description
is not an operator of the language either, which keeps its terms the
λ-terms that the model of functional relations interprets as Lean
functions
without unique choice: an arrow a functional relation determines is
named by the relation, and description is the theorem that a formula of
which a unique existential quantification holds holds, in every model,
at exactly one element of its variable's type
({name}`Geb.FreeTopos.Internal.description`). It follows from unique
choice, which holds in every model of the theory
({name}`Geb.FreeTopos.unique_choice`): the first projection of the
formula's pullback of truth is a monomorphism, whose characteristic map
is truth, and the inverse of the monomorphism's factorization, an
operation of the theory, gives the section after which the second
projection is the arrow, as {citet DubucSzyld2015}[], Proposition 1.21,
characterize the relations that are the graphs of arrows.

##### Types built in, mixing and completeness
%%%
tag := "mb-types-mixing-completeness"
%%%

State: complete. Its parts, in order:

* Complete. The arrow a functional relation determines, a definition of
  the combinators; binary coproducts and the initial object; and rose
  trees over a type of labels, with induction on rose trees.
* Complete. Citations between the two checkers.
* Complete. Declared definitions of the language and primitive arrows.
* Complete. Object definitions.
* Complete. Quotient types.
* Complete. The completeness theorems.
* Complete. The round trips of the compilation.

The arrow a relation determines is the second projection after the
inverse of the first projection of the relation's pullback of truth
({name}`Geb.FreeTopos.desc`), the construction of unique choice, which
is stated of it ({name}`Geb.FreeTopos.unique_choice`). It is defined
exactly where the relation is functional: a relation whose arrow is
defined is total and univalent ({name}`Geb.FreeTopos.functional_of_desc`),
since the inverse's definedness makes the first projection a
monomorphism and the lift of the identity's makes its characteristic map
truth. As a definition of the combinators in two objects and an arrow
({name}`Geb.FreeTopos.descDefn`, well formed by
{name}`Geb.FreeTopos.descDefn_wf`), it is a partial operation of the
theory's extension, whose axioms make it defined where its body is, and
at a functional relation its value is the arrow's
({name}`Geb.FreeTopos.eval_op_desc`). The partial Horn logic's
definedness carries the condition that a description operator of the
language would need proved; the compilation of a term model's arrow into
the combinators is this operation, and the language keeps no description
operator.

Binary coproducts and the initial object are types of the language. The
injections are primitive arrows
({name}`Geb.FreeTopos.Internal.inlPrim`,
{name}`Geb.FreeTopos.Internal.inrPrim`), and so is case analysis
({name}`Geb.FreeTopos.Internal.casePrim`): the arrow from the product of
the exponentials of two summands into a type to the exponential of
their coproduct into it ({name}`Geb.FreeTopos.caseArr`), so that the
analysis of a term by two functions is the application of the case
analysis of their pair to it, and the language gains no binder. The
arrow is the transpose of the copairing, in the context of the pair, of
the two evaluations ({name}`Geb.FreeTopos.copairIn`). In a cartesian
closed category the product with an object preserves coproducts, being
a left adjoint, so that an arrow from the product of an object and a
coproduct is determined by its composites with the products of the
object and the injections ({name}`Geb.FreeTopos.prod_coprod_ext`): the
category is distributive, and its initial object is strict
({citet CarboniLackWalters1993}[], Proposition 3.4), an object with an
arrow to it being initial ({name}`Geb.FreeTopos.eq_of_hom_zero`). The
rules are the computation of case analysis at each injection, a
rewriting; case analysis on the innermost variable of a coproduct type,
a formula proved at the left injection of a variable of the first
summand and at the right injection of a variable of the second, under
hypotheses that do not mention the variable; and every formula in a
context with a variable of the initial type. The checker with these
rules is proved sound as before
({name}`Geb.FreeTopos.Internal.coprodInd_sound`,
{name}`Geb.FreeTopos.Internal.zeroInd_sound`). The η of case analysis is
a theorem, proved by case analysis on its variable, and the arrow from
the initial object is a primitive arrow that a development may add,
about which the last rule proves every formula
(`GebTests/Prototypes/FreeTopos/InternalCoproducts.lean`).

The Boolean type is the coproduct of the terminal object with itself,
optional values of a type its coproduct with the terminal object, and
the finite types the iterated coproducts of the terminal object from the
initial object; the case analysis of the Boolean type is a conditional
that computes, which a formula does not. Products of more than two
factors and the finite types are not built in: the compilers choose
their representations, arrays and fixed-width numbers among them.

Rose trees over a type of labels are a data object of the theory, as
lists over a type of elements are: the initial algebra of the functor
taking an object to the product of the type of labels and the object's
list object ({name}`Geb.FreeTopos.lrose`,
{name}`Geb.FreeTopos.lroseRec`). Their operations and axioms follow the
others, so that no certificate's citation of an axiom by its index
moves. The language's fold of a rose tree folds either rose-tree object,
the one with natural numbers for labels that models the kernel's values
or one over a type of labels, and its computation at a construction is a
rule: the step at the pair of the label and the list of the folds of the
children, that list itself a fold of the children
({name}`Geb.FreeTopos.Internal.roseNode_sound`,
`GebTests/Prototypes/FreeTopos/InternalRoseTrees.lean`). Each type built
in is determined up to isomorphism by the universal property its axioms
state, and is constructed by the rest of the topos {citep Pare1974}[]
{citep MoerdijkPalmgren2000}[], so each extension is equivalent to the
free topos with a natural numbers object alone. The kernel gains the
same types when the Geb programs move to them, since a change of the
kernel moves every fixed point.

Induction on rose trees is a rule in the form of the uniqueness of the
fold: two terms in a context of a rose tree, each of which at a
construction is a step at the label and the list of its values at the
children, are equal ({name}`Geb.FreeTopos.Internal.roseInd_sound`). The
rule takes a context of the tree alone and no hypotheses, since the list
of a term's values at the children is a fold of the children, and a
fold's step is a term of a context of its own; its soundness is then the
uniqueness of the fold itself, with no parameter. A term with other
variables is brought under the rule by abstracting them, the fold's type
an exponential, as the definitions of appending and addition fold into
exponentials. The fold that rebuilds a tree is the identity by the rule,
with the fold that rebuilds a list, the identity by induction on lists,
cited at the children (`GebTests/Prototypes/FreeTopos/InternalRoseTrees.lean`).

Induction on rose trees with an induction hypothesis is a second rule,
beside those of the natural numbers and lists: a formula of a rose tree
innermost in its context holds when it holds at a construction, under
the hypotheses lowered past the tree and the hypothesis that it holds at
each child, the list of its values at the children being the list of
truths of the same length
({name}`Geb.FreeTopos.Internal.roseIndHyp_sound`). That list is a fold
of the children whose step mentions the context's other variables, a
fold with parameters. The rule's soundness is induction on the predicate
that the formula, curried over the parameters, is the function
constantly true ({name}`Geb.FreeTopos.truth_of_roseInd_param`): the
pullback of truth along that predicate is closed under the structure
map, as the premise gives at every arrow into a label and children at
each of which the formula is true, so the fold into it followed by its
inclusion is the identity, by the uniqueness of the fold
({name}`Geb.FreeTopos.truth_of_roseInd`).

Citations between the two checkers, complete. A development is one list
of declarations, each checked with the entries before it: a theorem of
the language with its derivation, or a sequent of the combinators with
its certificate ({name}`Geb.FreeTopos.Internal.Decl`). A derivation
proves an equation between two terms of a context, under any
hypotheses, by a certificate that proves the sequent the equation
compiles to ({name}`Geb.FreeTopos.Internal.compileEq`), and a
certificate cites a theorem of the language by the sequent it compiles
to ({name}`Geb.FreeTopos.Internal.Thm.seq`): the equation of its
conclusion's sides' arrows, or of its conclusion's arrow with truth,
after the inclusion of the subobject on which its hypotheses are true
where it has any. The sequent of a valid theorem is valid
({name}`Geb.FreeTopos.Internal.Thm.seq_valid`), and a cited equation is
sound by the certificates' checker's soundness
({name}`Geb.FreeTopos.Internal.cert_sound`). A certificate is checked in
the theory extended by the compilations of the language's definitions,
so a development citing certificates has no definitions of the
combinators before the language's; its own objects and arrows of the
combinators are object definitions and primitive arrows declared in it.
The prover's library of
the combinators opens a development that the language continues: the
language proves that appending the empty list gives the list by
induction, the prover proves that appending it twice does by rewriting
with that theorem, and the language cites the prover's certificate for
the same equation (`GebTests/Prototypes/FreeTopos/InternalCitations.lean`).

Declared definitions of the language and primitive arrows, complete. A
development's declarations are theorems of the language, sequents of
the combinators, definitions of the language, and primitive arrows
({name}`Geb.FreeTopos.Internal.Decl`), each checked with the constants
and the entries before it, so that the constants grow along the
development ({name}`Geb.FreeTopos.Internal.checkDev`). A definition is
checked by its compilation. A primitive arrow is a term of the
combinators in object parameters, with a domain and a codomain that are
types in them, which the language applies as before. It is confirmed by
the checker's inference of its domain and codomain, or by a certificate
of the sequent that its composite with the identities of its domain and
of its codomain is itself ({name}`Geb.FreeTopos.Internal.Prim.seq`),
since that composite is defined only where they are its domain and
codomain ({name}`Geb.FreeTopos.Internal.Prim.val_of_seq`); the
certificate may cite the theorems before it, whose validity uses only
the constants before them. A theorem valid with fewer constants is valid
with more, its formulas compiling to the same arrows
({name}`Geb.FreeTopos.Internal.Thm.Valid.mono`). A certificate checked,
or a primitive arrow inferred, in the theory extended by the
definitions so far is sound in every model of an extension of that
theory, since the certificates' checker and the inference are sound in
every model of a signature extending a theory's in which the theory's
axioms hold ({name}`Geb.PartialHorn.check_sound`,
{name}`Geb.FreeTopos.ExtEnv.Sound`). Every entry of a development that
checks is valid in every model of the theory extended by the
compilations of its definitions
({name}`Geb.FreeTopos.Internal.valid_of_checkDev`). A development
declares the constant one, confirmed by the inference, adding two,
confirmed by the prover's certificate, a definition applying adding
two, and a theorem applying the three
(`GebTests/Prototypes/FreeTopos/InternalConstants.lean`).

Object definitions, complete. An object definition is an object of
the combinators in object parameters, declared in a development
({name}`Geb.FreeTopos.Internal.Definition`) and confirmed by the
checker's inference of its definedness or by a certificate of it
({name}`Geb.FreeTopos.Internal.objConfirms`). It compiles to a
definition of the combinators, and its operation at types is a type, so
that typing remains a syntactic test, the object definitions of the
constants among the operations that build types
({name}`Geb.FreeTopos.Internal.IsTy`). The language's definitions and
the object definitions are one list, each the operation of its
position. A primitive arrow's types may name object definitions: the
inference confirms it where the canonical forms of its inferred domain
and codomain are those of its types. As the object definitions grow the
types, a development's invariant is stated at every assignment of
objects to the constants' object parameters rather than at types
({name}`Geb.FreeTopos.Internal.DefsVal`), and at types follows by
substitution. A development declares the pairs of an object parameter,
confirmed by the inference, the product of the natural numbers with
themselves, confirmed by the prover's certificate, arrows into and out
of the pairs, and theorems in a context of the pairs
(`GebTests/Prototypes/FreeTopos/InternalConstants.lean`). The partial
constructions whose definedness a certificate establishes, the
factorization through an equalizer and the descent through a
coequalizer, have as domains or codomains objects that object
definitions name, and enter a development as primitive arrows confirmed
by certificates; an arrow of a definition of the combinators, the arrow
a functional relation determines among them, enters as a primitive
arrow of its body.

Quotient types, complete. The quotient of a type by a relation, a
formula in two variables of the type, is declared in a development
({name}`Geb.FreeTopos.Internal.Decl`): the coequalizer of the two
projections of the relation's pullback of truth
({name}`Geb.FreeTopos.Internal.relPair`), an object definition, the
projection to it, a primitive arrow, and the theorem that related
elements have equal images, sound because a pair of related elements
factors through the pullback of truth, whose projections the projection
coequalizes ({name}`Geb.FreeTopos.Internal.relPair_coeq`). A formula
holds of every element of the codomain of a coequalizer's projection
when it holds at the projection's image of every element of its domain
(`quotInd`, {name}`Geb.FreeTopos.Internal.quotInd_sound`): the
projection is an epimorphism, by the uniqueness of the coequalizer's
factorization, and so is its product with an object, the product being
a left adjoint ({name}`Geb.FreeTopos.coeqProj_epi`,
{name}`Geb.FreeTopos.prod_coeq_ext`). The descent of a function is a
declaration citing the theorem that the function respects the relation:
a primitive arrow from the quotient, the coequalizer's factorization,
and the theorem of its computation at an image. Its definedness follows
in Lean from the cited theorem, applied in the environment of the
relation's pullback of truth, where the relation holds, rather than from
a certificate of the combinators, so that the program states no
certificate. A development takes the quotient of the pairs of natural
numbers by equal sums, applies the theorem of related elements to a
pair and the pair with zero added to its second component, descends the
sum and the sum with zero added, and proves the descents equal by
induction on the quotient
(`GebTests/Prototypes/FreeTopos/InternalQuotients.lean`). For an
equivalence relation, the quotient is isomorphic to the object of
equivalence classes that power objects construct, the image of the
arrow taking an element to its class, since in a topos an equivalence
relation is the kernel pair of its coequalizer; that isomorphism
follows the bootstrap (the road map). An equivalence relation and its
coequalizer state a quotient as programs state it, where the object of
equivalence classes states it as a set of subsets.

Completeness, complete. The partial Horn logic's term model and its
completeness theorem ({name}`Geb.PartialHorn.derivable_iff_valid`), of
the section on soundness and completeness, give the completeness of the
language citing certificates
({name}`Geb.FreeTopos.Internal.exists_certSeq_of_valid`), by a rule
that cites a certificate of the sequent a theorem compiles to under its
hypotheses ({name}`Geb.FreeTopos.Internal.Thm.seq`, sound by
{name}`Geb.FreeTopos.Internal.certSeq_sound`). The rule is the converse
of the citation of a theorem by a certificate: the arrow of an
environment in which the hypotheses hold factors through the subobject
on which their arrows are truth
({name}`Geb.FreeTopos.Internal.truthSub_lift`).

Round trips, complete. A combinator to its declared constant and a
term of the language to the constant of its compiled arrow are provably
the identity, each an equation valid in every model and therefore
proved. A primitive arrow applied in its object variables to the
variable of its domain compiles to its arrow after the identity, whose
equation with the arrow the partial Horn logic derives
({name}`Geb.FreeTopos.Internal.roundTrip_prim`). A term's compiled
arrow, declared as a primitive arrow and applied to the tuple of the
context's variables ({name}`Geb.FreeTopos.Internal.varsTerm`), equals
the term by the citation of a certificate
({name}`Geb.FreeTopos.Internal.roundTrip_term`).

#### Functional relations and the checker of Gödel's T
%%%
tag := "functional-relations"
%%%

State: complete. The model of functional relations is complete, with
the converse of the rule set's models, and the choice whether Gödel's T
keeps its own checker is made, by a measurement with labels that are
bitstrings and the translation's correctness: the checker of Gödel's T
is retired.

The choice follows the constructions.

The model of functional relations is a model of the theory in Lean
without
`Classical.choice`: its objects are the types of `Type`, and its arrows
functional relations between them, relations under which each element
of the domain is related to exactly one element of the codomain. Lean's
types with functions are not such a model. The inverse of the
factorization of a monomorphism through the pullback of truth along its
characteristic map takes an element of that pullback, which records
that some element of the domain has the given image, to that element,
and a proof that one exists yields no term of a type without
`Classical.choice`, though the element is unique. The arrow a
functional relation determines is the relation itself, so that unique
choice holds in the model by construction, as it holds in the free
topos by the arrow a functional relation determines there. The model
is the construction of a topos from a type theory by its types and
provably functional relations, after {citet LambekScott1980}[], over
Lean's propositions; the language's own term model is the same
construction over the language's provability.

It is made in five parts, in order:

* Complete. A topos with chosen structure and the data objects in
  dependent form ({name}`Geb.FreeTopos.ChosenTopos`): a record of the
  theory's operations, their arguments typed by their domains and
  codomains, and of its equational axioms. It presents the models the
  partial Horn theory presents, as a generalized algebraic theory
  presents what an essentially algebraic one does, and the typing
  axioms hold in it by the operations' types.
* Complete. The record of Lean's types and functional relations
  ({name}`Geb.FreeTopos.relTopos`), its laws, the exponential's and the
  classifier's among them, proved without `Classical.choice`
  ({name}`Geb.FreeTopos.relData_laws`), which the axiom linter checks.
  The exponential is the type of functional relations, the classifier
  `Prop`, and the inverse comparison of a monomorphism relates an
  element of the pullback of truth to the element whose image it is
  ({name}`Geb.FreeTopos.FunRel.chiInv`) rather than choosing it.
* Complete. The converse of the rule set's models, for the record:
  every record gives a model of the theory
  ({name}`Geb.FreeTopos.ChosenTopos.isModel`), its sorts the record's
  objects and its arrows with their domains and codomains, each
  operation defined where the typing axioms make it defined. The
  validity of every axiom is proved by one procedure, which evaluates
  the hypotheses into equations of objects and arrows, substitutes
  those of variables, and closes the evaluated conclusion by the laws.
  At the record of types and functional relations it gives the model of
  functional relations.
* Complete. Lean's functions as functional relations: the graph of a
  function determines it ({name}`Geb.FreeTopos.FunRel.ofFun_injective`),
  and the graphs are closed under composition, pairing, copairing, the
  folds of the data objects, and currying with evaluation, so that a
  sequent a certificate proves, or a development that checks, equates
  the functions whose graphs its sides evaluate to
  ({name}`Geb.FreeTopos.eq_of_check`,
  {name}`Geb.FreeTopos.eq_of_checkDevelopment`): the link between the
  kernel's denotations and the model's arrows on which the choice
  whether Gödel's T keeps its own checker turns. A test derives, from
  the prover's development, that the right
  fold of lists with the empty list and construction is the identity.
* Complete. The bridge from mathlib: an elementary topos of the
  repository's class, with chosen data objects, initial algebras of
  mathlib's endofunctor algebras, and chosen limit cones for its
  subobject classifier's squares, gives a record
  ({name}`Geb.FreeTopos.Elementary.chosenTopos`). The class states the
  classifier's squares to be pullbacks by a proposition, from which the
  inverse comparison is computed only by `Classical.choice`, so their
  limit cones are chosen as the class chooses its other limits. Its
  subject is the correspondence with mathlib's structures, which use
  `Classical.choice`, and it is admitted to it as the constructive-only
  rules provide.

The choice whether Gödel's T keeps its own checker follows the model of
functional relations. Its options are two.
In the first, Gödel's T keeps its checker and prover, and an equation
between kernel programs is proved in it. In the second, its checker is
retired, and such an equation is proved in the Mitchell–Bénabou
language, about the translation of the kernel's terms into the
language's. The two mix already, since a proof in Gödel's T may cite an
equation between kernel terms that the metalogic proves. The factors
are these.

* What each states. Gödel's T states equations between kernel terms of
  a type, under equations as hypotheses, and proves them with induction
  on lists, trees and labels. The language has the connectives and the
  quantifiers, subobjects, description and quotients, and is complete,
  citing the combinators' certificates. The next proof in Gödel's T,
  the type checker's preservation of types by weakening, is an
  implication between typings, which Gödel's T states as an equation
  between functions of a context, proved by an induction whose
  hypothesis is an equation between lists of functions, and which needs
  its prover to rewrite at applications under binders; the admission of a
  stronger checker has the same form.
* Size and time. On the benchmark's seven theorems the certificates of
  Gödel's T have 2071 nodes and check in 29 milliseconds, the
  language's derivations 169 nodes and 2.4 milliseconds, and the
  combinators' shared certificates 18754 nodes and 0.9 seconds. The
  language's derivations are of statements written in it, not of
  translated kernel programs. The δ rules of Gödel's T evaluate a primitive at
  literals in one step, by the host's arithmetic; the natural numbers
  object is unary, so a label's literal translated to it has the size
  of its value, and label arithmetic at literals is a fold. The
  kernel's programs are rich in literals: an atom is a list of
  character codes.
* Trust. The validity of Gödel's T is defined by the Lean denotations of
  kernel terms. The metalogic's is validity in every model, and it
  bears on kernel programs through one theorem in Lean, now proved
  (below): the translation of a kernel term represents, in the topos of
  types and functional relations, the term's denotation, by a logical
  relation that relates a tree to the tree of its labels' bitstrings
  and is built by products, functional relations and lists at the other
  types. Its induction's cases are the representations' closure under
  composition, pairing, copairing, the folds and currying with
  evaluation, together with the primitives. Either option needs the
  theorem as soon as a proof in Gödel's T cites the metalogic. The
  metalogic states the soundness of the checker of Gödel's T, which
  Gödel's T cannot prove of itself; the soundness
  of each stays in Lean.
* Implementation. Retiring the checker of Gödel's T leaves the
  metalogic's checker, the
  larger, as the one checker written in Geb that is trusted; keeping it
  keeps two rule sets, each specified in Lean and implemented in Geb,
  and two provers.
* Work. Keeping Gödel's T continues its prover, with rewriting under
  binders, and its proofs; the metalogic's checker and prover are
  written in Geb in either case. Retiring it adds the translation of
  kernel terms in Geb, and the prover's front end reading programs and
  statements from files in the datatype language, as the prover of
  Gödel's T does; the translation in Lean and its correctness in Lean are
  complete, and the proofs in Gödel's T, prelude, nat, check, equations
  and datatype, remain
  citable.
* One language. Writing the Mitchell–Bénabou language during the
  bootstrap ({ref "when-mb-written"}[When the Mitchell–Bénabou language
  is written]) made the language the one
  mathematics is written in. Keeping Gödel's T writes proofs about programs in a
  second logic; the translation of a kernel term is itself a λ-term.

The factors favour retiring the checker of Gödel's T, which removes a rule
set, its specification and its implementation from what is trusted, and
the redundancy of two provers, unless the measurement below shows the
cost prohibitive. The cost of literals has a remedy of its own, which
the measurement takes: labels that are bitstrings, the initial algebra
of the functor taking an object to its sum with the terminal object and
two copies of itself, whose universal property gives its computation
and uniqueness rules as the natural numbers object's gives theirs, so
that a literal has the size of its binary representation and arithmetic
at literals is a fold over its bits. The bitstrings are the list object
of the coproduct of the terminal object with itself, since the sum of
one with two copies of an object is the sum of one with the product of
two and the object: their fold and its uniqueness are the list object's
composed with the coproduct's, and the theory, the checker and their
proofs are unchanged. A label is the bitstring of its index in the
bijective numeration of {citet Oitavem2010}[]
({name}`Geb.Oitavem.unrank`), least significant bit first, in which
every bitstring is the numeral of exactly one number; Lean's lists of
Booleans and rose trees of them are the same carriers. The repository's
value representation is rose trees of bitstrings
(`Geb/Prototypes/RoseTree.lean`), and its type-checking prototypes
build decision problems from expressions of the algebra of
{citet Oitavem2010}[], whose expressions define exactly the logspace
functions on bitstrings, by their syntax alone
(`Geb/Prototypes/Typechecker/Oitavem.lean`); labels that are bitstrings
bring the kernel's values, the value representation and that algebra to
one carrier.

The choice is made by measurement, in these parts, in order:

* Complete. The translation of kernel types and terms into the
  language, in Lean ({name}`Geb.FreeTopos.Translation.term`): the base
  type of trees to the rose-tree object over the bitstrings, a label to
  its numeral ({name}`Geb.FreeTopos.Translation.numeral`), the unit,
  product, function and list types to their objects, and each term
  former, the kernel's constants and its primitives to terms and
  definitions of the language ({name}`Geb.FreeTopos.Translation.lib`), a
  fold whose step uses the context folding into functions of it. The
  primitives' arithmetic is structural recursion on the bits, since the
  numeral of a bit before a bitstring denotes twice the bitstring's
  number, plus one, plus the bit: addition and comparison from the least
  significant bits, a successor as the carry; equality likewise, decided
  by the first unequal bits rather than by the comparison, which reaches
  the most significant; subtraction likewise, of a
  number at most the first; multiplication by doubling; division by
  long division; and iteration of a step twice the rest's number of
  times and then once or twice. A test checks each against the natural
  numbers' operations.
* Complete. The literals' cost. The prelude, the reader and the type
  checker, 97 definitions of 6218 nodes with 306 quoted trees of 461
  nodes, translate to definitions of 9501 nodes, of which 1685 are the
  numerals' bits and ends, where unary numerals took 25420 nodes, 16411
  of them successors; the translation's library has 681
  (`GebTests/Prototypes/FreeTopos/Translation.lean`, which prints them).
* Complete. The proofs. Each theorem of the proofs in Gödel's T is
  proved in the language by its prover, from the translation of its
  statement, the facts the axioms of Gödel's T state of the primitives
  proved as lemmas:
  Lambek's lemma, that a tree is rebuilt from its unfolding, by the
  uniqueness of the rose tree's fold, from the fold of a list by
  construction and the fusion of two folds of lists, each by list
  induction; and the addition of one, addition to zero and the addition
  of a successor on bitstrings, which Gödel's T takes from its axiom that
  addition iterates the successor, by induction on the bitstrings, case
  analysis of their bits and, for the functions of the first summand,
  extensionality. The nodes of the certificates of Gödel's T and of the
  language's derivations, the terms they name counted, the case analyses
  of bits among the latter, and the least of three times each checker
  takes, the lemmas each development proves before the theorems of
  Gödel's T in
  rows of their own, as `GebTests/Prototypes/FreeTopos/TranslationProofs.lean`
  printed them while it also checked the certificates of Gödel's T; it
  prints the language's columns alone:

:::table +header
*
  * File
  * Nodes of Gödel's T
  * Language's nodes
  * Bit steps
  * Time of Gödel's T
  * Language's time
*
  * prelude
  * 1748
  * 475
  * 0
  * 11 ms
  * 9.1 ms
*
  * nat, lemmas
  * none
  * 12214
  * 58
  * none
  * 582 ms
*
  * nat
  * 323
  * 184
  * 0
  * 2.6 ms
  * 3.6 ms
*
  * check
  * 82602
  * 2022
  * 32
  * 539 ms
  * 81 ms
*
  * equations, lemmas
  * none
  * 79
  * 0
  * none
  * 4.6 ms
*
  * equations
  * 3449
  * 541
  * 2
  * 59 ms
  * 8.3 ms
*
  * datatype, lemmas
  * none
  * 79
  * 0
  * none
  * 4.3 ms
*
  * datatype
  * 6384
  * 1037
  * 0
  * 52 ms
  * 22 ms
:::

Three properties of the prover and the checker the measurement rests
on. Innermost normalization, the strategy of the prover of Gödel's T,
does not
reach the normal form of the type checker's statement within fifteen
minutes, since it normalizes the cases the checker's conditionals
discard; the language's prover reduces to weak head normal forms first
({name}`Geb.FreeTopos.Internal.eval`), so that a fold whose datum
computes selects its case before the cases are normalized. It reduces
an argument that an abstraction uses more than once before substituting
it, so that its value is computed once rather than at each use, which,
with unary labels, took the type checker's time from 287 milliseconds
to 163 and datatype's from 106 to 35. And the
checker computes the contexts of a congruence's children, which type a
fold's start and datum, only where a rewritten child is in a context of
its own ({name}`Geb.FreeTopos.Internal.congCtxs`), which divides the type
checker's time by four. The prover proves the
bitstrings' lemmas by case analysis of a bit anywhere in the context
({name}`Geb.FreeTopos.Internal.bySplit`), from extensionality and the
case analysis of an innermost variable, so that the checker's rules
are unchanged.

The cost does not forbid retiring the checker of Gödel's T. The
language's derivations are smaller than the certificates of Gödel's T,
the type
checker's by a factor of 40, and check faster in every file but nat,
whose theorems check in about the time of Gödel's T. The lemmas on the
bitstrings' addition, which Gödel's T takes as an axiom, are proved once
and cost 12214 nodes and 582 milliseconds, 10908 of the nodes the
induction on functions that proves the addition of a successor.

The translation is correct
({name}`Geb.FreeTopos.Translation.translation_sound`). Each definition
of the library, compiled and unfolded, represents in the topos of types
and functional relations the Lean function it computes, the arithmetic
through the indices of the bitstrings in the bijective numeration. A
logical relation relates each kernel type's denotation to its
translation's value ({name}`Geb.FreeTopos.Translation.KRel`), a label to
the bitstring of its index, and its fundamental lemma states that a
kernel term's translation, in a represented context, has the type the
kernel's checker infers and represents the term's denotation
({name}`Geb.FreeTopos.Translation.repC_term`). A program's translation
represents, definition by definition, the globals the kernel loads, and
an equation whose translation a development proves holds in the
kernel's semantics at each value of its context that has a
representation. The values of the types of first order, whose function
types have domains of data, all have one, so that such a theorem is
valid ({name}`Geb.FreeTopos.Translation.thm_valid`); a value of a
function type whose domain contains a function type has one by unique
choice, which the internal language validates and Lean's logic without
`Classical.choice` does not.

The restriction to types of first order is Lean's rather than the
translation's, and it has a factoring that separates the two. Unique
choice, the principle that a relation relating each element to exactly
one element is the graph of a function, the axiom of unique choice of
{citet ContenteMaietti2024}[], section 3.2, stated in Lean as a
proposition ({name}`Geb.FreeTopos.UniqueChoice`), makes the
representation of every function type total on functional relations,
so that every type's representation relates its values bijectively.
Taken as a hypothesis, it gives the theorem for every type without
`Classical.choice`
({name}`Geb.FreeTopos.Translation.thm_valid_of_uniqueChoice`). Lean
proves it from `Classical.choice` ({name}`Geb.FreeTopos.uniqueChoice`),
and the two give the theorem for every type
({name}`Geb.FreeTopos.Translation.thm_valid_classical`), in two modules
of their own, admitted to the axiom linter's allowlist; every model of
the theory validates unique choice without `Classical.choice`
({name}`Geb.FreeTopos.unique_choice`). The hypothesis thus marks the
one step that a proof of the theorem inside the free topos takes from
the topos's own logic.

The decision follows: the cost is not prohibitive and the translation
is sound, so the checker of Gödel's T is retired, and an
equation between kernel programs is proved in the Mitchell–Bénabou
language, about the programs' translations. Its consequences are these.

* The metalogic's checker is the one checker written in Geb that is
  trusted. A proof about kernel programs bears on them through the
  translation's soundness in Lean, for the types of first order without
  `Classical.choice` and for every type under unique choice.
* The translation joins it in what is trusted, written in Geb, since a
  Geb program states what the checker checks; its agreement with the
  translation in Lean is proved, as the checker's is.
* The checker of Gödel's T, its prover and their proofs are removed. Its
  statements remain ({name}`Geb.GoedelT.Thm`), and the theorems its
  proofs proved are stated as pairs of definitions and proved in the
  language (`GebTests/Prototypes/FreeTopos/TranslationProofs.lean`).
  The weakening and the substitution of kernel terms,
  `bootstrap/subst.geb`, are programs, which the proofs about the type
  checker are about.
* A stronger checker is admitted by the proof, in the metalogic, that a
  Geb program translates its certificates into the metalogic's
  derivations with the same conclusions.
* The bootstrap's fixed points are unchanged: the checker and prover of
  Gödel's T were outside the compiler's source closure, which
  `scripts/bootstrap.sh` compiles.

## Improvements
%%%
tag := "improvements"
%%%

The following are known limitations of what is constructed, each with
the change that removes it.

* Diagnostics of the Geb compiler. Running
  `geb-kernel run bootstrap/compiler.img mainReport SOURCE REPORT` writes
  a tree in the kernel image format. Both compiler stages implement this entry.
  On success the root has label 1 and its only child is the checked bundle.
  On failure its label identifies the rejecting stage and its children identify
  the occurrence. Text errors (2) carry the byte offset, including the input
  length at end of file. Reserved names (3) and module errors (4) carry the
  top-level form index. Expansion errors (5) carry the flat form index, the
  declaration name and the number of earlier forms of that name. Datatype
  typing (6), recognizer generation (7), kernel reading (8) and kernel
  typing (9) carry the declaration name. A name is a tree of label
  zero over its bytes, empty for an unnamed form. Indices and offsets start at zero.
  The image and Lean backends consume the same result, writing their usual
  bytes on success and an empty file on rejection. The Lean host uses the
  reported occurrence to locate the error in the original sources. It adds
  the seed's explanation for modules, or the operand and its expected and
  actual types for a typing failure, and leaves existing output in place
  ({ref "editing"}[Editing]).
* Compile time. In one run on one machine the compiled compiler,
  `geb-compile`, checks the stage-0 compiler's program, of 132
  kilobytes of source, in 0.9 seconds, the stage-1 compiler's, of 209,
  in 2.0, the proof runner's, of 570, in 7.3, and the metalogic's, of
  487, in 5.9; it emits the stage-1 compiler's Lean in 2.6, where the
  stage-1 compiler's image run by the Lean evaluator takes 7.9. The
  modes `image`, `lean` and `check` differ by the backend alone. The
  driver computes the program's bundle once, for the backend and for
  the names of its definitions, which the check of a manifest's entry
  points reads. `geb-compile profile` divides the time among the stages
  the host composes (`GebHost/Compiler.lean`); in seconds:
  :::table +header
  *
    * Stage
    * Stage 1
    * Proof runner
    * Metalogic
  *
    * Reading and the reserved atoms
    * 0.1
    * 0.3
    * 0.3
  *
    * Elaboration of modules
    * 0.2
    * 0.7
    * 0.6
  *
    * Expansion, its decoding and erasure
    * 0.2
    * 0.9
    * 0.7
  *
    * Typing
    * 0.6
    * 2.1
    * 1.7
  *
    * Recognizers
    * 0.1
    * 0.4
    * 0.3
  *
    * The reader's resolution and the kernel's check
    * 0.5
    * 1.6
    * 1.4
  :::
  Each stage's time is linear in the program. Copies of
  `bootstrap/free-topos/theory.geb` under other module names, after the
  four sources before it in the metalogic's program, check in 0.3, 0.6,
  1.0, 1.7, 3.0, 5.9 and 12.4 seconds at 0, 1, 2, 4, 8, 16 and 32
  copies: each copy adds from 0.3 to 0.4 seconds, every stage's share
  of them alike, the lexer's among them. Before, the elaboration of
  modules, the typing and the reader's resolution each searched a list
  of every declaration at each name, a fold that visits the whole list,
  and the same copies took 0.3, 1.0, 1.8, 4.5 and 10.6 seconds at 0, 1,
  2, 4 and 8. A name is now found in a trie over the digits of its
  characters (`bootstrap/trie.geb`), in the time of its length. The
  elaboration of modules holds the names visible in a block and the
  modules declared in tries (`bootstrap/modules.geb`). The typing and
  the reading keep the declarations before a form in tries, and check
  the form against the declarations it mentions alone, the names of its
  atoms and those the typing derives from them, by the functions of
  `bootstrap/stage1/typing.geb`, `bootstrap/reader.geb` and
  `bootstrap/check.geb`, which search the lists they are given and
  whose definitions are unchanged, a definition's references then given
  their positions in the bundle (`bootstrap/stage1/expansion.geb`,
  `bootstrap/support.geb`). A form's time is so that of its own length
  and of the declarations it mentions. That a form checked against the
  declarations it mentions is checked as against them all is tested and
  not proved: `geb-compile agree` compares the two on a program, the
  first definition the typing rejects, the kernel forms written, the
  bundle read and the kernel's verdict, and
  `scripts/tests/test-support.sh` asserts their agreement on every
  manifest's program and on programs that name a declaration through
  the names the typing derives ({ref "verification-boundary"}[The
  verification boundary]). The expansion still searches the list of its
  declarations at a constructor and at a type abbreviation, and the
  kernel's markers are searched at a case analysis, each a small part
  of the stages' time at the bootstrap's programs.
  With a directory of kept states (`--cache DIRECTORY`, of `geb-compile`
  and of `geb-author`), a manifest's program is compiled a layer at a
  time (`GebHost/Layers.lean`): the stages are folds of a program's
  forms from a state, and the state after each layer is kept under the
  layers' texts and the compiler's identity and read by a later
  compilation that begins with the same layers. The elaboration of
  modules is run again over those layers, its state holding tries that
  share their parts and are not kept. In one run on one machine, on the
  metalogic's eight layers, a check with no state kept takes the time
  of a check without the directory and half as much again, the states
  written after each layer, and a check with every state kept about a
  quarter of it. The bundle is the one compiled without the directory,
  byte for byte (`scripts/tests/test-layers.sh`). Where a later layer
  first refers to an earlier datatype's recognizer, the reader inserts
  it into the saved kernel forms at the datatype's original position. `scripts/bootstrap.sh` still
  compiles each layer of a manifest with the layers before it by the
  image under the evaluator; its check, which compiles every manifest's
  program beside the fixed points, took 14.1 minutes before these
  changes ({ref "measurements"}[The measurements]) and is not measured
  since ({ref "downstream-authoring"}[A Geb library and its downstream
  application]).
* Editor latency. The VS Code extension checks the selected checkout's
  host sources, dependencies, toolchain and executable. Lake builds the
  requested tools on first use and when their build inputs change.
  A warm command runs the executable directly. On one machine a small
  downstream client compiled in about 0.2 seconds through the editor
  launcher, compared with 10.6 seconds through Lake and 0.11 seconds
  invoking the executable directly. These times exclude the editor UI.
  Navigation keeps a host process for the selected program. Its index
  retains the parsed sources and proof documents and the module and
  proof scopes through each file. A changed input invalidates its
  checkpoint and all later ones. A change in the module depth bound
  invalidates every checkpoint. Each operation requests its own fields.
  The editor tests move an imported declaration in an unsaved buffer,
  change its documentation and exports, then query it from a client.
  The host tests also change imports on disk and in proof documents.
  For example, at the use of `Prelude.and` in `stage1/typing.geb`, a
  warm stage-1 host answered hover in about 2 milliseconds and completion
  in about 20. The first query after inserting a line in the prelude
  took about 0.3 seconds, including reindexing its dependants. These
  timings include the JSON round trip and exclude the editor.
* Repeated proof search and example checking. The saved-file check and
  Prove Statements share the selected workspace folder's proof cache.
  In the downstream client, the first prove searches two theorems. An
  unchanged repeat takes both from the cache and writes the identical
  replayable certificate. The compile, run and interact commands share
  the workspace's kept layers. Each example extends the final state in
  memory with its own two expressions. On one Linux arm64 host, the
  template with 15, 22 and 46 examples took respectively 1133, 1518 and
  2856 milliseconds to compile without a cache. With an empty layer
  cache the times were 209, 223 and 264 milliseconds, on an unchanged
  repeat 157, 178 and 213, and after adding one definition to the client
  layer 188, 217 and 247. These are medians of five invocations of the
  executable, repeating the client's example to vary the count. In the
  same four conditions, running `Client.run` on three bytes took 124,
  147, 94 and 123 milliseconds. Copying those bytes through the
  template's `Copy.step` took 124, 139, 95 and 129 milliseconds.
* The equivalence of the word-level codec with
  {name}`Geb.RoseTree.wire`, tested and not proved, which is the first
  of the decision gates of the value-representation chapter.
* Memory. The plain representation takes about 480 bytes of memory per
  byte of input to the host driver; the optimized representation of the
  value-representation chapter removes most of it.
* Folds that read their children's results twice. The type checker
  `typeIn`, the resolver `resolve` and the other folds at pairs of a
  subtree and a function whose step reads the list of its children's
  results more than once are the only definitions of the bootstrap's
  programs that an elementary-affine typing with first-order data
  exempted rejects ({ref "choice-of-machine"}[The choice of machine]).
  A step that splits the list once, as the datatype language's
  structural recursion does, contracts no list of functions; where the
  step loops over the children's functions, the loop composes them
  into one function and the step returns it, a loop inside a closure
  over the argument not being typable. The sources proper to the metalogic
  are written in those forms, but for the conversion checker's step at the
  application of a theorem. That step, the rewriting of the rejected
  compiler folds and the check of the decorations of whole bootstrap
  programs in the build, which depends on those rewritings, follow the
  bootstrap, whose end point requires no such typing
  ({ref "interaction-net-affine-certificates"}[Elementary-affine
  certificates]).
* Depth of the Geb reader. The tokenizer, the Base64 decoder and the parser keep
  their state as data. Each folds over its input in reverse, so neither scanning a
  byte nor consuming a token adds a pending call. The parser keeps open lists in
  its explicit stack. `Prelude.reverseIter`, shared with the serializer, iterates
  over the unread suffix and the reversed prefix. The stage-0 regressions compare
  compilation after a long comment with the seed and count 65,536 consecutive forms.
  The serializer's list processing uses data accumulators: digit
  reversal iterates over an unread suffix, preorder traversal iterates
  over a work list of trees, and packing folds from the last bit to the
  first, prepending each completed byte. A fold counts the nodes to
  bound the traversal; its call depth follows the tree's depth, not its
  width or the length of its labels or bit stream. Each step puts the
  node's children before the remaining work and prepends its reversed
  header to the reversed output, which is reversed once at the end.
  The tests of
  `GebTests/Prototypes/Serializer.lean` compare its bytes with the seed's
  and read them back, at byte and label-length boundaries, a wide tree,
  a long label and a nested tree.
* Test time. The stage tests compare the Geb compilers with the seed at
  elaboration, where Lean's evaluator runs the library's compiled code
  (`lakefile.toml`), so the executables by which `scripts/bootstrap.sh`
  runs the fixed points would not shorten them: in one run on one
  machine the stage-0 compiler compiles its own source in about six
  seconds in a test and by `geb-kernel run` alike, and a program of a
  few definitions in 0.18 seconds against 0.32, the executable starting
  a process for each. Reading and checking the compiler took 0.13 of those
  0.18 seconds. The stage tests now load the compiler's entries once and apply
  them to each input. On the kernel's examples the stage-0 comparison took
  0.5 seconds with one load and 3.0 seconds with repeated loading.
  A change to a Geb source rebuilds the test modules that read it
  at elaboration and their importers, each group of sources being a
  dependency of a library of the modules that read it (`lakefile.toml`);
  a change to a source of the stage-0 compiler rebuilds the stage tests
  and the tests that import them, those of the kernel's programs and of
  the metalogic's loading among them, and neither the developments about
  the bootstrap's programs nor the modules checking their certificates,
  which read their programs from committed images
  ({ref "downstream-authoring"}[A Geb library and its downstream
  application], step 7). The seed's reading of modules is among those
  modules' imports: the command that declares a program's loading
  (`GebTests/Prototypes/ProgramCommand.lean`) reads the program's
  entries from its manifest, and the reading of manifests
  (`Geb/Prototypes/Kernel/Manifest.lean`) imports
  `Geb/Prototypes/Kernel/Modules.lean` for its test of a keyword. A
  change to that module, as a form added to the elaboration of modules
  is with the change to `bootstrap/modules.geb`, therefore rebuilds the
  modules checking the certificates, in 32 minutes at four processes in
  one run, though it changes no program they are about. The generator of
  the certificates does not import it, so its searches do not run. The
  test of a keyword declared apart from the elaboration removes the
  dependency.
* Compositions of prover computations. `Combinator.Comp.bind A B` passes
  the value of type `A` and the resulting state to a continuation whose
  computation returns a `B`. The compiler emits an instance for each pair
  of types used. The agreement proofs identify their common Lean denotation
  after erasure ({ref "polymorphic-definitions"}[Polymorphic definitions]).
* A bundle keeps definition names. The separate kernel annotation record
  relates binders and comments in the durable source to core vertices.
  Extend that correspondence through module and datatype elaboration
  ({ref "documents-annotations"}[Documents and annotations]).
* Proof time. The prover finds the weakening proof in about a minute
  and the checker checks it in half of one, most of both normalizing the
  checker afresh at each of the label's cases, whose cost is the
  substitutions of β-reduction and of the folds' steps. Recursion
  equations of the checker and of the traversal at a construction,
  proved once and rewritten by with their folds left unexpanded, shorten
  both; a substitution that shifts a substituted term once rather than
  at each binder, and leaves a closed one in place, is a tenth to a fifth
  faster, and would replace the language's by a `csimp` lemma proving the
  two equal; and a stored derivation would leave the check alone, and
  spare the substitution test, which proves weakening again as a lemma
  before its own theorem.
* The checker, the term traversal and the expression expansion export
  `Check.typeInStep`, `Subst.travStep` and `Datatype.expandExprStep`.
  Weakening, substitution, normalization and the expansion's identity use these
  names in their proof documents wherever a lemma refers to the corresponding fold
  ({ref "development-scripts"}[Abbreviations, folds and searches]).
* The time of the developments stated in Geb. The prover written in Geb,
  compiled, finds the developments of weakening and substitution together
  in about fifty minutes and that of the expansion's identity in about ten
  on one machine, and their certificates replay in about five; the lemmas
  before each theorem take a minute or less, and the rest is the weak
  normalization of the checker and of the expansion at the cases of a
  label, as in the deducers' searches. The developments are therefore
  proved by `slow-checks.yml` and not by the routine checks. A development
  resumed from its cache ({ref "proof-cache"}[The cache of a development])
  is searched for the theorems that changed alone: with none changed, in
  one run on that machine, `check` takes 16 seconds for the developments
  of weakening and substitution and 28 for that of the expansion's
  identity, and `prove`, which replays the certificate, about two minutes
  for each.

## The next phase
%%%
tag := "the-next-phase"
%%%

The Lean host, library and downstream client are the subjects of
{ref "downstream-authoring"}[A Geb library and its downstream application].
The release workflow checks the packaged tools against that client
(`docs/rules/ci-and-workflow.md` § Releases). Its editor uses the proof cache and navigation
index. The stage tests load each compiler once per comparison, and the Geb
reader scans and parses source text in constant call depth
({ref "improvements"}[Improvements]). The compilers, metalogic and library
use definitions with explicit type parameters
({ref "polymorphic-definitions"}[Polymorphic definitions]).

The proofs about the compiler's components are complete: the type
checker's preservation of types by weakening and by substitution and the
identity of the datatype language's expansion on programs of kernel forms
({ref "goedel-t"}[Gödel's T]). So are the two items that followed them:

* The metalogic's checker, its prover and the translation of kernel
  programs written in Geb ({ref "logic"}[The logic]): the checker
  compared with the Lean checker on valid and malformed derivations and
  proved in Lean to agree with it; the prover, its tactics and the
  combinator prover, each proved in Lean to agree with its Lean
  prototype, so that the prover written in Geb constructs exactly the
  certificates the Lean prover constructs; and the translation proved in
  Lean to agree with the Lean translation. During the bootstrap it lets
  the proofs about programs be made without the Lean prototype, and is
  the checker every stronger checker is admitted beside. After the
  bootstrap it checks the proofs the road map lists, written in Geb, and
  is the checker of a host or a backend without Lean, which cannot run
  the Lean checker.
* The reader's inverse to the printer: the printers of terms and of
  programs, in Lean and in Geb, are partial, writing nothing for a term
  that is not well formed or for names of definitions that would not read
  back, and the readers read text as bytes, rejecting a character beyond
  a byte, so the retraction laws hold without hypotheses
  ({ref "kernel-in-lean"}[The kernel runs in Lean]). The printer written
  in Geb, `bootstrap/printer.geb`, and the resolution of the Geb reader
  are each proved in Lean to agree with their Lean counterparts at every
  input, so that the Geb reader inverts the Geb printer by the Lean
  retraction (`GebTests/Prototypes/FreeTopos/Agreement.lean`). The
  proof is by agreement rather than in the metalogic, where reading back
  a printed numeral would need the arithmetic of decimal numerals,
  division and remainder by ten on the bitstrings, which no proof in the
  metalogic has needed.

The finite-net representation, confluence across schedules and
graph-runtime refinement of the interaction-net arm are also complete
({ref "choice-of-machine"}[The choice of machine]). The compiler
simulation transfers the sequential adequacy theorem to graph execution:
every schedule of an accepted closed tree-to-tree application terminates,
and every normal result reads back its denotation. The arm's
continuation follows the bootstrap.

The following work can proceed in parallel with the external client.
Where the work changes a compiler source, its generated artifacts are
integrated in sequence.

* Stronger checkers ({ref "metalogic-and-checker"}[The metalogic and its
  checker]), complete, described below: the measurement that decides
  the rules of the checker with a step of conversion is made, and that
  checker is written in Lean and transcribed into Geb, in sources of
  their own that change no source of the program whose typing's
  soundness is proved, and its agreement proved, the environment
  machine's and that of the check of a development's declarations with
  it; the provers and the tactics, in Lean and in Geb, name by its
  steps the reductions whose derivations have more nodes than a bound,
  the tactics written in Geb constructing exactly the certificates the
  Lean tactics construct, and the stored developments' certificates are
  its certificates, their reductions within the bound. The `literals` script
  evaluates primitives at literals in Lean and Geb for addition, the truncated
  difference, multiplication, equality, less, division, remainder and
  the logarithm. The steps in their order, and what remains of them,
  are stated in {ref "conversion-continuation"}[Completing the checker
  with a step of conversion].
* Port the datatype-soundness deductions from their Lean drivers. The
  deduction at an atom is ported: its document declares the relation at
  the datatype language's types and the statement of the soundness at a
  source form, which the deductions at the other forms are stated in
  ({ref "datatype-atom"}[The soundness of the datatype language at an
  atom]). The subsequent document, `bootstrap/proofs/datatype-list.proofs.geb`,
  proves the cases for `quote`, `nil`, `if`, `cons`, `fst`, `snd`,
  `pair` and `let`. Its successor, `bootstrap/proofs/datatype-apply.proofs.geb`,
  proves the soundness at the application of a head that no keyword names
  to further elements, the development of `DatatypeApply.lean`, with the
  equations of the expansion, the typing, the erasure and the reader at
  such a list as hypotheses. The Lean development proves them by
  normalizing first the tests their reductions are blocked on. The
  document after it, `bootstrap/proofs/datatype-stages.proofs.geb`,
  proves them by normalization under the hypotheses that no keyword names
  the head, the expansion's fold and the erasure's each stated by a
  definition that names its step, and with them the soundness at such a
  list without those hypotheses. The document after that,
  `bootstrap/proofs/datatype-lam.proofs.geb`, proves the soundness at an
  abstraction, the developments of `DatatypeApp.lean` and
  `DatatypeLam.lean`: it declares the soundness at an expanded form, which
  the stages after the expansion read alone, proves it at an abstraction
  over one binder and at the abstractions over each binder of a list in
  turn, as the expansion writes an abstraction over a list of binders, and
  proves from it the soundness at a source form
  ({ref "datatype-atom"}[The soundness of the datatype language at an
  atom]). Its successor, `bootstrap/proofs/datatype-assembly.proofs.geb`,
  proves the developments `datatype-expansion` and `datatype-assembly` of
  `DatatypeAssembly.lean`: the expansion of a list, where it is present,
  is a list or the checked node of a case analysis or of a structural
  recursion, and has its head's present where the head is a list; and,
  from the soundness at an application, the soundness at a list headed by
  an atom that no keyword names and at a list headed by a list.
  `bootstrap/proofs/datatype-data.proofs.geb` imports the assembly
  document and proves the
  development `datatype-data` of `DatatypeData.lean`: a value related at
  a datatype is related at the type of trees; the reader resolves the
  list of a term alone, which the erasure writes for the term's
  representation, as the term, where no keyword of the reader names it;
  and the soundness at the term gives the soundness at the
  representation.
  `bootstrap/proofs/datatype-datum.proofs.geb` imports that document and
  proves the developments `datatype-datum` and `datum-case` of
  `DatatypeDatum.lean`: the typing's form of a source form is the form;
  the erasure and the expansion of numeral abbreviations fix a source
  form at which the typing's test of a datum holds; the fold of the
  relation at the datatype language's types rebuilds the type it reads,
  so that a member's quotation is related at the datatype a form names;
  and the soundness at a datum.
  `bootstrap/proofs/datatype-decode.proofs.geb` also imports the representation document
  and reuses its `read-expansion-unnamed`. It proves the stage equations at `decode`,
  the conditions on the recognizer's name, the kernel typing of the operands and convergence
  of the conditional that the erasure writes. `bootstrap/proofs/decode-case.proofs.geb`
  imports the decoding and datum documents. Its `decode-sound` resolves the global
  recognizer under the decoded tree's binder and uses `datum-related` to supply the
  member-quotation hypothesis of `decode-body`.
  `bootstrap/proofs/datatype-folds.proofs.geb` also imports the assembly
  document and proves the `datatype-folds` development of
  `DatatypeFolds.lean`. It relates the constants carrying the kernel
  reader's annotations at the datatype checker's types and derives
  soundness for any number of further arguments.
  `bootstrap/proofs/datatype-lists.proofs.geb` imports the representation
  and folds documents and proves the `datatype-lists` development of
  `DatatypeLists.lean`: the soundness at every list headed by a keyword
  whose form a document before proves sound, the typing giving no type
  to a list of fewer or more further elements than the form takes; and
  the soundness at every list, given that at its elements, at their
  children and at the lists headed by `datum`, `decode`, `case` and
  `cata`. The `datatype-sound` development of `DatatypeSound.lean` is in
  `bootstrap/proofs/datatype-sound.proofs.geb`. At each node the induction
  proves soundness both at the node and at its children, giving the list
  theorem its hypotheses about the children and grandchildren.
  `bootstrap/proofs/datatype-case.proofs.geb` imports the documents of
  the soundness at a decoding and at the fold constants and proves the
  `datatype-case` development of `DatatypeCase.lean`: a constructor's
  test holds at the constructor's label alone, and the constructor a
  clause names passes its test where some constructor of its label does;
  and the bindings the erasure writes of a clause's variables, each to
  the head of the scrutinee's children remaining and those to their
  tail, converge to a value related at the type the typing's walk of the
  variables gives, given the soundness of the clause's body at every
  context. The document `bootstrap/proofs/datatype-den.proofs.geb`
  proves the `datatype-den` development of `DatatypeRecognizer.lean`.
  Each rule gives the value of a writer form from the values of its
  operands and the reader's hypotheses about its names.
  `bootstrap/proofs/datatype-walk.proofs.geb` proves the `datatype-walk`
  development, the walk of a constructor's field tests and the right fold
  of the test of the rest of its children.
  `bootstrap/proofs/datatype-recognizer.proofs.geb` proves the
  `recognizerDev` development, the test of a datatype's constructors and
  the bits of a tree's memberships.
  `bootstrap/proofs/datatype-recognizer-fold.proofs.geb` proves the
  `recognizerFoldDev` development, the recognizer of a datatype.
  `bootstrap/proofs/datatype-constructor.proofs.geb` proves the
  `constructorDev` development, the fields of a datatype's constructors.
  `bootstrap/proofs/datatype-constructor-body.proofs.geb` proves the
  `constructorBodyDev` development, the constructors' bodies.
  `bootstrap/proofs/datatype-constructor-lam.proofs.geb` proves the
  `constructorLamDev` development, the abstractions over the fields.
  `bootstrap/proofs/datatype-constructor-nest.proofs.geb` proves the
  `constructorNestDev` development, the soundness of the constructors'
  definitions.
  `bootstrap/proofs/datatype-program.proofs.geb` proves the
  `datatype-program` development of `DatatypeProgram.lean` for the runs
  of `Typing.checkAll` over concatenated forms, markers and forms following
  a rejection.
  `bootstrap/proofs/datatype-program-read.proofs.geb` uses those runs and the
  equality lemmas of `normalization-base.proofs.geb` to prove the reader's and
  typing's steps at `def`, `deftype` and `defnum` and the preservation of failure
  through their runs.
  `bootstrap/proofs/datatype-program-expand.proofs.geb` proves the expansion's
  steps at `def`, `deftype`, `defnum` and `defn` and the preservation of
  failure through its run.
  `bootstrap/proofs/datatype-program-prefix.proofs.geb` proves the beginnings
  of the runs and the reversal of forms.
  `bootstrap/proofs/datatype-program-out-step.proofs.geb` proves the
  expansion's step from a state with forms written.
  `bootstrap/proofs/datatype-program-out.proofs.geb` proves the expansion's
  run from a state with forms written.
  `bootstrap/proofs/datatype-program-lists.proofs.geb` proves the indices
  of names in lists extended by further names.
  `bootstrap/proofs/datatype-program-lookup.proofs.geb` proves the typing's
  lookups and the extension of the reader's terms.
  `bootstrap/proofs/datatype-program-inv.proofs.geb` proves the invariants a
  definition's reading preserves.
  `bootstrap/proofs/datatype-program-kernel.proofs.geb` proves the kernel
  check's runs over a program's terms.
  `bootstrap/proofs/datatype-program-plain.proofs.geb` proves the test of
  the definitions' bodies.
  `bootstrap/proofs/datatype-clauses.proofs.geb` imports the case
  document and proves the `datatype-clauses` development of
  `DatatypeClauses.lean`: the erasure of a clause converges to a value
  related at the clause's type where the scrutinee passes the test of
  the clause's constructor; the erasure keeps the parts of a clause's
  metadata that the typing reads; the chain of conditionals the erasure
  writes of the clauses converges to a value related at the clauses'
  type, by induction on the clauses, given the soundness of their
  bodies; and a member of a datatype passes the test of one of the
  constructors of the datatype's marker.
  `bootstrap/proofs/datatype-case-sound.proofs.geb` imports the clauses
  document and proves the `datatype-case-sound` development of
  `DatatypeCaseSound.lean`: where the expansion's parts of the clauses
  are present, each clause has two elements and the metadata have the
  shape the expansion writes; the soundness at expanded forms holds at
  the typing's node of a case analysis, the scrutinee bound once around
  the chain of the clauses, given that at the scrutinee and at each
  body; and the soundness holds at every list the keyword of case
  analyses heads, given that at the list's elements and at their
  children, a list of fewer elements than a case analysis has being
  read as an application of the keyword's atom.
  `bootstrap/proofs/datatype-cata.proofs.geb` imports the case-sound
  document and proves the `datatype-cata` development of
  `DatatypeCata.lean`: the bindings the erasure writes of a structural
  recursion's clause's variables, a flagged field's variable to the
  forcing of its suspended result and an unflagged one's to the head of
  the children remaining, converge to a value related at the type the
  typing's walk of the entries gives, given the soundness of the clause's
  body at every context.
  `bootstrap/proofs/datatype-cata-clauses.proofs.geb` proves the
  `datatype-cata-clauses` development of `DatatypeCataClauses.lean`: the
  soundness of a structural recursion's clause, from the walk's at the
  environment and named context the split's and the children's bindings
  extend.
  `bootstrap/proofs/datatype-cata-chain.proofs.geb` proves the
  `datatype-cata-chain` development of `DatatypeCataChain.lean`: the chain
  of a structural recursion's clauses is that of a case analysis's at the
  node's test, scope and environment, with the clause of a structural
  recursion.
  `bootstrap/proofs/datatype-cata-sound.proofs.geb` proves the
  `datatype-cata-sound` development of `DatatypeCataSound.lean`: the
  kernel's fold of trees whose step sees the node converges at every tree
  to a suspended result related at it, and a structural recursion's
  erasure resolves to the kernel's term of its parts' resolutions.
  `bootstrap/proofs/datatype-cata-core.proofs.geb` proves the
  `datatype-cata-core` development of `DatatypeCataCore.lean`: the
  soundness at expanded forms at the typing's node of a structural
  recursion, given that at the scrutinee and at each body.
  `bootstrap/proofs/datatype-cata-src.proofs.geb` proves the
  `datatype-cata-src` development of `DatatypeCataSrc.lean`: the soundness
  at every list the keyword of structural recursions heads, given that at
  the list's elements and at their children, in the form in which
  `every-tree-sound` of `datatype-sound.proofs.geb` takes it as a
  hypothesis.
  `bootstrap/proofs/datatype-closed.proofs.geb` proves the
  `datatype-closed` development of `DatatypeClosed.lean`: the soundness at
  every tree without hypotheses, those of `every-tree-sound` discharged by
  the soundness at the lists headed by the keyword of a datum and of a
  decoding at every number of further elements, and by
  `case-headed-sound` and `cata-headed-sound`.
  The `datatype-program-*` documents, from
  `bootstrap/proofs/datatype-program-empty.proofs.geb` to
  `bootstrap/proofs/datatype-program-closed.proofs.geb`, prove the
  developments of `programSoundGroups` in `DatatypeProgramSound.lean`: the
  invariant's parts at the states the passes over a program's forms begin
  in and under the passes' steps, the steps at each kind of form, the
  induction on the forms, and the soundness of a whole program, with
  hypotheses and as one formula without them. Proof documents state
  theorems over the datatype language
  ({ref "typed-statements"}[Statements over the datatype language]), and
  the case analysis of a member of a datatype, which a proof about the
  members of a datatype with constructors of fixed numbers of fields
  takes, is a tactic and a script
  ({ref "member-cases"}[The case analysis of a member of a datatype]).
  The soundness
  of typing is already proved with the prover written in Geb
  ({ref "datatype-completion"}[The datatype language's completion]).
  The `datatype-app` search has been timed with and without the check at
  storage, with independent replay of the saved certificate
  ({ref "searches-remaining"}[The searches' remaining time]).
  Passing searches are cached by their inputs (`scripts/pre-push.sh`).

The work on hosts and machines other than Lean's does not proceed
before the bootstrap ends
({ref "after-the-bootstrap"}[After the bootstrap]): what remains of the
elementary-affine decorations, which is the rewriting of the folds that
read their children's results twice
({ref "improvements"}[Improvements]), `resolve`, `typeIn` and
`expandExpr` among them, and the check in the build; the benchmark of
the first-stage graph runtime against the kernel denotation; the
stage-2 development of closed-function nets
({ref "interaction-net-stage-two"}[Stage 2: closed-function nets]); and
the comparison of machines, which precedes the production runtime and
the Rust host. A change that the measurement of the compiler's time
locates in `resolve`, `typeIn` or `expandExpr` is made during the
bootstrap, and is not held to a form the affine search accepts.

The admission of stronger checkers rests on the checker written in Geb
and its agreement, and two are required by the bootstrap. The provers
compare the sides of an equation in their normal forms under rewriting
rules, a conversion that the metalogic's checker does not compute but
checks step by step in the derivation, so the first is a checker with a
step of conversion to a normal form under named rules, which the checker
computes, admitted by the translation of that step into the derivation
the provers construct. The evaluation of primitives at literals, which the
language derives by folds over their bits, is a family of its rules, each
step translated into that derivation. Which rules it carries was decided,
as the choices of when the Mitchell–Bénabou language is written and
whether Gödel's T keeps its own checker were, by measurement: the nodes
of the stored certificates' derivations, counted by rule
(`GebBench/Prototypes/FreeTopos/Rules.lean`, printed by
`lake exe geb-bench`), locate the steps it would take at once. At the
first measurement 99 in 100 of the derivations' nodes lay in rewritings,
the derivations that a rule proving a formula takes as premises, and 69
in 100 were compositions, congruences and identities; the rules at the
root were, in decreasing order, β, the unfolding of definitions, the
folds' computations, the projections of pairs, earlier theorems, the case
analyses of bits and the hypotheses. One step of conversion in place of
each rewriting leaves about one node in ninety. The terms the rules name,
counted as trees, had ten times the derivations' nodes, two thirds of
them the instances of the theorems the derivations apply. The checker in
Lean, `Geb.FreeTopos.Internal.convCheck`, therefore takes as its steps
the prover's reductions under the rules a step names, the innermost
normalization and the reduction to a depth through weak head normal
forms, and the application of a theorem whose instance is found by
matching its conclusion against the formula. A step of conversion
computes the reduction's result alone: the derivation the reduction
computes is one the base checker accepts with that result, a theorem in
Lean (`Geb.FreeTopos.Internal.eval_checked`), so that each step is
admitted by its translation, that derivation, without the derivation
being checked, and the checker's soundness is the base checker's. The
case analyses of bits, the steps of the labels' arithmetic, were 1 in 100
of the nodes at that measurement, beside the unfoldings and β-steps
around them that the count by rule does not attribute to them. The
evaluation at literals is written in Lean beside the checker
(`Geb/Prototypes/FreeTopos/Literals.lean`): a step rewrites the
library's arithmetic at numerals to the numeral of its value, computed
by the arithmetic of the natural numbers, where the development's
theorems include the definitions' equations at the numerals' bits, which
the prover proves; its translation is the rewriting by those equations,
which reaches that numeral by a proof in Lean by recursion on the bits
(`Geb.FreeTopos.Literals.checked_of_eval`). Measured against the base
checker (`GebBench/Prototypes/FreeTopos/Literals.lean`), at numerals of
six decimal digits the base checker takes 0.14 seconds on the prover's
derivation of a sum and 27.1 seconds on that of a product, a step of
conversion performing the prover's reduction about as long, the
reduction's own time, and the step of evaluation from 0.01 to 0.05
milliseconds at every size measured.
The terms Canonical finds modulo the computation rules are its first
certificates ({ref "search-synthesis"}[Search and synthesis]). The second
is the checker of holes, admitted beside
the first rather than beside the metalogic's checker: its certificates
are the first's with leaves for open obligations, its translation targets
the first, and its soundness rests on the first's, as each of Milawa's
levels rests on the one below. Its conclusions are conditional, the
obligations of the holes implying the goal, which the metalogic's checker
can state ({ref "authoring-compatibility"}[Authoring across bootstrap
revisions]). One checker admitted beside another admitted checker shows
the admission repeatable. Its Lean implementation checks open sketches
with conditional validity and returns conversion certificates for
completed sketches. Open sketches translate to conditional certificates
through closed lemmas, including open rose-tree uniqueness premises and
embedded sequent certificates. The Geb implementation replays these
certificates with the conversion checker ({ref "typed-holes"}[Typed holes]).
The checker of the shared certificates, admitted
by unsharing, a translation that spells out each index as its term and
each rule of the oracle as the typing lemmas the prover emits without it,
speeds the developments of the combinators' certificates, which the
proofs about programs do not cite; it is required by the bootstrap if
measurement shows the checking or storage of cached certificates to need
it, and follows the bootstrap otherwise (`TODO.md` § Triggers).
During the bootstrap a stronger checker shortens the
proofs about the compiler's components, whose derivations have from
600000 to 1240000 nodes and take from 30 to 40 seconds to check: with
their reductions named by steps the stored certificates have one node
in 185 of the derivations', and their checks, which perform the steps'
reductions, take longer, so that the stored certificates are kept at
derivations
({ref "conversion-continuation"}[Completing the checker with a step of
conversion]). After
the bootstrap it bears on the size of the proofs of the mathematics the
road map lists, and adds decision procedures and tactics as single
steps without adding to what is trusted.

The second host follows the bootstrap, and the parts of the
authoring sequence that follow their consumers wait on those consumers
({ref "authoring-sequence"}[The sequence and its acceptance]).

### Completing the checker with a step of conversion
%%%
tag := "conversion-continuation"
%%%

The first stronger checker, the checker with a step of conversion, is
written in Lean and proved sound relative to the base checker, with its
evaluation at literals for the arithmetic named above. It is written
again in Geb, with its environment machine and its check of a
development's declarations, and the checker written in Geb is proved in
Lean to agree with it at every certificate none of whose steps names a
prepared theorem, and its check of a development at every list of
declarations with such certificates. The Lean the compiler emits runs
the machine in Lean in place of the machine written in Geb, by that
agreement.
The provers and the tactics, in Lean and in Geb, name by its steps the
reductions whose derivations have more nodes than a bound, and the
stored certificates are its certificates, their reductions within the
bound.
Acceptance: the checker in Lean is proved sound relative to the base
checker ({name}`Geb.FreeTopos.Internal.convCheck_sound`); the checker
written in Geb and its check of a development are proved in Lean to agree
with it; the provers and the tactics written in Geb are proved to
construct exactly the Lean ones' certificates; and the provers' bound
({name}`Geb.FreeTopos.Internal.stepBound`) is fixed by a measurement
recorded in {ref "measurements"}[The measurements], the stored
certificates being those the provers construct at that bound. The value
of the bound is not a condition: a bound above the nodes of every stored
derivation, at which the stored certificates hold no step, meets it as a
lower bound does. The bound decides, reduction by reduction, the trade
the Poincaré principle names {citep BarendregtBarendsen2002}[]: a step
replaces a derivation by a computation the checker performs, which
shortens the certificate and lengthens its check where the reduction
rewrites little of the term it traverses. The questions of
{ref "conversion-open"}[The questions that remain open] bear on the
bound's value and on the time of the checks, and are not conditions of
the acceptance. The acceptance is met: the bound is above every stored
derivation, fixed by the measurement of each step against the
derivation it replaces. This
section states what is written, the steps in their order with what
remains of them, and the constraints each of them carries.

#### What is written

* `Geb/Prototypes/FreeTopos/Internal/Conversion.lean`: the rules of the
  certificates ({name}`Geb.FreeTopos.Internal.ConvRule`), the
  certificates as rose trees of them
  ({name}`Geb.FreeTopos.Internal.ConvDeriv`), the checker
  ({name}`Geb.FreeTopos.Internal.convCheck`) and its soundness
  ({name}`Geb.FreeTopos.Internal.convCheck_sound`,
  {name}`Geb.FreeTopos.Internal.Thm.valid_of_convChecks`). A rule is a
  rule of the base checker (`base`), the innermost normalization under
  named rules with its fuel (`norm`), the reduction to a depth through
  weak head normal forms (`eval`), the application of a theorem whose
  instance is found by matching (`applyMatch`), the evaluation at
  literals, with the index of its equations among the development's
  theorems (`lit`), or the reduction by the environment machine with its
  fuel, the definitions it unfolds, the primitives that build a rose-tree
  fold's lists and the prover's rules it rewrites by at the roots of its
  normal form, theorems and hypotheses among them (`machine`).
* `Geb/Prototypes/FreeTopos/Internal/ProveChecked.lean`: the soundness
  of the prover's reductions
  ({name}`Geb.FreeTopos.Internal.normalize_checked`,
  {name}`Geb.FreeTopos.Internal.eval_checked`), that the derivation
  each computes is one the base checker accepts with the result it
  computes. The steps `norm` and `eval` rest on them.
* `Geb/Prototypes/FreeTopos/Internal/Reduce.lean`: the prover's
  reductions computing their results alone
  ({name}`Geb.FreeTopos.Internal.normalizeR`,
  {name}`Geb.FreeTopos.Internal.evalR`), each the projection of the
  reduction that computes a derivation
  ({name}`Geb.FreeTopos.Internal.normalizeR_eq`,
  {name}`Geb.FreeTopos.Internal.evalR_eq`), by which the steps `norm`
  and `eval` compute their results. The compiler computes them by the
  rules with each theorem's matching prepared once and by the reduction
  it runs in place of the prover's
  ({name}`Geb.FreeTopos.Internal.normalizeR_eq_normalizeRFast`,
  {name}`Geb.FreeTopos.Internal.evalR_eq_evalRFast`), so that a step
  takes the time of the prover's reduction, and a rule of a stored
  certificate that names a theorem is prepared where its step is
  checked.
* `Geb/Prototypes/FreeTopos/Internal/Provers.lean` and the tactics of
  `Geb/Prototypes/FreeTopos/Tactics/`: the provers of equations and the
  tactics composed from them, whose proofs are certificates. A reduction
  that rewrites, and whose derivation has more nodes than a bound
  ({name}`Geb.FreeTopos.Internal.stepBound`,
  {name}`Geb.FreeTopos.Internal.derivSize`), is the step naming it by
  its rules, its fuel and its depth
  ({name}`Geb.FreeTopos.Internal.normalizeC`,
  {name}`Geb.FreeTopos.Internal.evalC`,
  {name}`Geb.FreeTopos.Internal.stepped`), a prepared theorem among
  the rules named as the theorem
  ({name}`Geb.FreeTopos.Internal.NormRule.unprepare`); one whose
  derivation is within the bound keeps the derivation
  ({name}`Geb.FreeTopos.Internal.liftDeriv`); and one that does not
  rewrite is the identity. The checker performs a step's reduction,
  which traverses the whole term and tries its rules at each node, and
  walks a derivation along its rewritings alone, so that a derivation
  of few nodes is checked sooner than its reduction is performed
  ({ref "measurements"}[The measurements]); the bound is above the
  derivations of the stored developments (step 4 below). The reduction
  itself is the
  prover's, which computes a derivation, so that a search and the check
  of a step it names compute by the same compiled reduction. The rules of
  the language are rules of the certificates under their own names, so
  that a tactic's node of a rule of the language is written as a
  derivation's.
* `Geb/Prototypes/FreeTopos/Internal/Machine.lean`: the environment
  machine ({name}`Geb.FreeTopos.Internal.machineReduce`), which
  evaluates a term in an environment of values, an abstraction to its
  closure, lazily: an argument, a component, a datum and a fold's start
  are delayed, a node whose value the runtime computes on its first
  reading and keeps ({name}`Thunk`), beside its source. Its values are
  trees of the same W-type as terms
  ({name}`Geb.FreeTopos.Internal.Val`). Its normal form is taken in a
  context under abstractions and the steps of folds, by evaluation and
  reading back {citep BergerSchwichtenberg1991}[]: a closure's body or a
  fold's step is evaluated in its environment extended by fresh
  variables, de Bruijn levels, so that its environment's values are
  shared rather than read back, and the context of a fold's step holds
  the type of the normal form of the fold's start, list or tree. Each
  node of the normal form, its children's
  taken, is rewritten at its root by the rewriting the machine is given,
  which reads the context and the number of binders passed; the step
  `machine` gives the prover's rules it names
  ({name}`Geb.FreeTopos.Internal.machineRw`), theorems and hypotheses
  among them. A rewritten term is evaluated again, and so is a node that
  eliminates a child within which a rewriting changed a term.
* `Geb/Prototypes/FreeTopos/Internal/MachineSound.lean`: the machine
  rewrites as the base checker does
  ({name}`Geb.FreeTopos.Internal.machineReduce_reaches`): every value
  reads back to a term the evaluated term rewrites to, by the base
  checker's rules at the root, congruences in the node's context and
  the congruence at an abstraction's body, whose context the
  abstraction's type extends and at a fold's step, whose context the
  fold's types extend, and a
  delayed value's source rewrites to its value; a rewriting at a root of
  the normal form is the base checker's by its rule
  ({name}`Geb.FreeTopos.Internal.rootRewrite_checked`), under the
  hypotheses weakened past the binders passed. The step `machine` rests
  on it.
* `Geb/Prototypes/FreeTopos/Internal/Encoding.lean` and
  `Geb/Prototypes/FreeTopos/Internal/Accelerate.lean`: the acceleration
  of the reduction by the machine
  ({ref "speed-and-second-host"}[Speed and a second host]). The first
  states the representation of the checker's data as trees of numbers,
  at which the agreements of the programs written in Geb are stated, and
  the reading of a tree as the datum it represents, which has a value
  only at a representation
  ({name}`Geb.FreeTopos.Internal.Encode.encTerm_of_decTerm`,
  {name}`Geb.FreeTopos.Internal.Encode.encGlobals_of_decGlobals`,
  {name}`Geb.FreeTopos.Internal.Encode.encEntry_of_decEntry`). The second
  gives, for a reduction of trees, the function that is the machine in
  Lean at the trees that represent the checker's data and the given
  reduction elsewhere
  ({name}`Geb.FreeTopos.Internal.Accelerate.machineRun`), which is the
  given reduction where that agrees with the machine at the
  representations
  ({name}`Geb.FreeTopos.Internal.Accelerate.machineRun_eq`), and the
  function that runs both and compares them
  ({name}`Geb.FreeTopos.Internal.Accelerate.machineRunShadow`,
  {name}`Geb.FreeTopos.Internal.Accelerate.machineRunShadow_eq`). The
  reading of a step's rules has no value at a rule of the checker or a
  prepared theorem, at which the reduction written in Geb runs.
* `Geb/Prototypes/FreeTopos/Internal/ConvDevelopment.lean`: the
  developments whose theorems carry derivations of the base checker or
  certificates of the conversion checker, and whose records of the
  indices at which the evaluation at literals is ready the checker is
  given ({name}`Geb.FreeTopos.Internal.checkConvDev`), sound by the base
  development's invariant with the readiness of the indices recorded,
  which any check whose steps keep it keeps
  ({name}`Geb.FreeTopos.Internal.valid_of_checkConvDev`).
* `Geb/Prototypes/FreeTopos/Internal/ByMachine.lean`: the translation of
  a development's derivations, each join the machine also joins replaced
  by two steps of the machine, at the formulas the base checker proves
  at a derivation's nodes; a step at a side whose rewriting cites
  theorems and hypotheses unfolds the definitions the rewriting unfolds
  and rewrites by those it cites. The translation is checked rather than
  trusted.
* `Geb/Prototypes/FreeTopos/Literals.lean`: the evaluation at
  literals. A literal ({name}`Geb.FreeTopos.Literals.Val`) is a
  numeral, the bitstring of a number's index in Oitavem's enumeration
  ({name}`Geb.FreeTopos.Literals.val`,
  {name}`Geb.FreeTopos.Literals.num`), a comparison's result, or a pair
  of numerals. The definitions evaluated
  ({name}`Geb.FreeTopos.Literals.Sym`) are the library's empty bitstring
  and bits, emptiness, the successor, doubling, the predecessor, the
  conditionals at bitstrings and at comparisons, addition,
  multiplication, equality, comparison, less, the difference of a number
  at most the first, the truncated difference, the quotient and the
  remainder, and the logarithm; {name}`Geb.FreeTopos.Literals.Sym.host`
  computes each by the arithmetic of the natural numbers, the difference
  of a number at most the first having no value where the second is
  greater, and the quotient and the remainder by zero being zero and the
  dividend. {name}`Geb.FreeTopos.Literals.eval` has a value only at a
  term built entirely of those definitions, pairs and their components
  over literals, so that the kernel's division and remainder, the
  components of the quotient and the remainder's pair, evaluate. The
  equations ({name}`Geb.FreeTopos.Literals.lemmas`) are one theorem for
  each case of the arguments' least significant bits, in a fixed order,
  each the definition's own recursion at the bits. The step of the long
  division ({name}`Geb.FreeTopos.Literals.divStep`) reads the rest's
  quotient and remainder in the branches of its case analyses, so its
  equations substitute the rest's call for the variable the definition
  binds to it; the call occurs in the branches under the case analyses'
  abstractions, which a rewriting by congruence does not enter, and the
  proof rewrites it only after a case analysis has selected a branch.
  The equations of the case analysis at pairs include one whose third
  branch is a case analysis, so that no case analysis is typed; its
  instance is stated as the substitution in the equation
  ({name}`Geb.FreeTopos.Literals.reaches_selSel`), since a case analysis
  built from its branches renames them under its abstractions where the
  instance substitutes them, and the two agree only up to that
  renaming. The fold inside the logarithm, into the pair of the length
  and whether a bit is one, is a term of its equations
  ({name}`Geb.FreeTopos.Literals.lenOneT`) rather than a definition
  evaluated, since it occurs in a term only where the logarithm is
  unfolded, which the reduction preceding a step of evaluation does
  not do.
  {name}`Geb.FreeTopos.Literals.ready` tests that the development's
  theorems from an index on are those equations in that order, that the
  constants' definitions have the signatures the evaluation assumes, and
  that the comparisons' results have their type, the latter two with no
  object variables and in the empty context, which the evaluation's
  terms and types do not read; it holds with more constants and entries
  ({name}`Geb.FreeTopos.Literals.ready_mono`). A development tests it
  once, at a declaration recording the index
  ({name}`Geb.FreeTopos.Internal.ConvDecl.ready`), and the checker is
  given the indices recorded, so that a step of evaluation reads the
  record in place of the test. The
  soundness, {name}`Geb.FreeTopos.Literals.eval_reaches`, is by
  recursion on the bits, through a theorem for each definition that
  rewriting by the equations reaches the numeral of its value
  ({name}`Geb.FreeTopos.Literals.reaches_add`,
  {name}`Geb.FreeTopos.Literals.reaches_mul` and the others); it proves
  that a derivation exists, and no step constructs one.
* `GebTests/Prototypes/FreeTopos/Literals.lean`: a development of the
  equations, first the rebuildings of bitstrings by the folds of
  addition, the successor, the case analysis of lists, doubling and the
  predecessor, by induction on bitstrings, then the equations, by
  normalization with the rebuildings as rules, so that a step of
  evaluation names the index of the first equation after the
  rebuildings. Its tests check the development, its record of
  readiness at that index and its rejection at another, the steps the
  checker accepts and those it rejects, and the agreement of the evaluation with
  the definitions unfolded and normalized at every pair of numbers below
  a bound. `GebTests/Prototypes/FreeTopos/InternalConversion.lean` tests
  the other steps.
* `GebBench/Prototypes/FreeTopos/Rules.lean` counts the stored
  certificates' nodes by rule, the rules of the language and the steps
  of conversion, and
  `GebBench/Prototypes/FreeTopos/Literals.lean` makes the measurement of
  the arithmetic at numerals stated above. The latter takes about six
  minutes of `lake exe geb-bench`, which `slow-checks.yml` runs daily,
  most of them the base checker and the reduction on products. It
  reduces through weak head normal forms: at numerals of eight decimal
  digits, the innermost normalization of a product did not complete in
  a run of the bench.
* `bootstrap/free-topos/literals.geb`, `bootstrap/free-topos/machine.geb`
  and `bootstrap/free-topos/conversion.geb`: the evaluation at literals,
  the environment machine and the checker written in Geb, a layer of the
  metalogic's program (`bootstrap/metalogic.manifest`) after the
  prover's and before the tactics', whose proofs are its certificates. A
  certificate is encoded as a derivation
  is, a rule of the language at its position and the steps of conversion
  and the application of a theorem at the positions after them, so that
  the step at a rule of the language is the base checker's step
  (`checkStep` of `bootstrap/free-topos/derivation.geb`) at the rules
  the premises stand for. The steps `norm` and `eval` take the term of
  the prover's reductions written in Geb that compute a derivation
  (`normalizeD` and `evalD` of `bootstrap/free-topos/prove.geb`), whose
  agreement is proved, and so compute the derivation they discard;
  reductions computing their results alone are not written in Geb. The
  provers written in Geb name a reduction by its step (`normalize` and
  `eval` there, each the reduction that computes a derivation followed
  by the step in place of a derivation of more nodes than the bound,
  `stepped`, `dSize` and `stepBound`), a prepared theorem named as
  the theorem (`ruleNode`), and the proof-source runner checks what
  they prove by the check of a declaration read as one with a
  certificate (`certStep`, `checkCertDev`). The step of the machine
  calls the reduction at the data of the step, every argument a tree
  (`machineRun`), the definition that `bootstrap/accelerations` binds
  to the machine in Lean. The evaluation at literals
  represents a bitstring by the number it denotes, its index in the
  enumeration, which is the label whose numeral it is, so that it
  computes each definition by the kernel's primitives on labels and
  writes a value's numeral by the translation's (`trNumeral`); the
  definitions evaluated are a table of their indices, objects and types,
  which the evaluation and the test of readiness search, and the
  equations are built as {name}`Geb.FreeTopos.Literals.lemmas` builds
  them. The machine applies each level of its recursion to a list of
  jobs at once (`machB`, `machStepB`), in the form of the prover's
  reduction ({ref "interaction-net-affine-certificates"}[Elementary-affine
  certificates]): a job is one of the machine's three operations at its
  arguments, and a level runs six rounds, each applying the level below
  once to the jobs that the jobs' states wait for. The machine in Lean
  delays a value as a {name}`Thunk`, computed on its first reading and
  kept, which the kernel has no form of; the value of a {name}`Thunk` is
  its function's, so the machine written in Geb, in which the level that
  builds a delayed node computes its value, is the same function of the
  term reduced. A free variable of the machine is a de Bruijn level, an
  integer, negative at the variables of the reduced term's context, and
  the Geb sources have no integers. The level stays an integer, and the
  transcription encodes it as the coproduct of the natural numbers with
  themselves, as {name}`Int` is constructed: the level of a binder the
  normal form has passed, which is not negative, or the index in the
  reduced term's context of the variable of a negative level. The level
  of the variable of index `j` past an environment under `k` binders is
  the first, at `k - 1 - j`, where `j < k`, and the second, at `j - k`,
  otherwise; under `D` binders the first, at `l`, reads back to the
  variable of index `D - 1 - l`, and the second, at `m`, to that of index
  `D + m`, so that the two operations on levels are case analyses over
  the arithmetic of natural numbers. A natural number counted from the
  context's length would make the evaluation
  ({name}`Geb.FreeTopos.Internal.Machine.eval`) read that length, which
  it does not read, and would give no level to a variable past the
  context, at which the machine would fail or its soundness assume the
  term's scope, where
  {name}`Geb.FreeTopos.Internal.machineReduce_reaches` assumes none. The
  check of a development (`checkConvDev`) reads a declaration as
  {name}`Geb.FreeTopos.Internal.ConvDecl` has it, a declaration of the
  base checker, a theorem with a certificate, or the record of the
  evaluation's readiness, and gives the state
  {name}`Geb.FreeTopos.Internal.checkConvDev` gives: the constants, the
  entries, and the indices at which the evaluation is ready.
* `GebTests/Prototypes/FreeTopos/Agreement/Literals.lean`,
  `GebTests/Prototypes/FreeTopos/Agreement/Machine.lean` and
  `GebTests/Prototypes/FreeTopos/Agreement/Conversion.lean`: the
  agreements. The evaluation written in Geb gives the encoded term of the
  value {name}`Geb.FreeTopos.Literals.eval` gives, at every term; its
  equations are the encodings of {name}`Geb.FreeTopos.Literals.lemmas`;
  its test of readiness is {name}`Geb.FreeTopos.Literals.ready`'s, at
  every constants, entries and index. The machine written in Geb gives,
  at every encoded term, context and depth of recursion, the encoding of
  what {name}`Geb.FreeTopos.Internal.machineReduce` gives
  (`machineReduce_eq`), at a predicate and a rewriting related to the
  machine's: a level is the image of a function of its jobs, and that
  function's rounds from the state a job starts in are the step of the
  machine's operation at the operations of the depth below, so that a
  depth of recursion is exhausted in Geb exactly where it is in Lean. The
  checker written in Geb is related to
  {name}`Geb.FreeTopos.Internal.convCheck` at every encoded certificate
  none of whose steps names a prepared theorem, whose matching, a
  function, no tree encodes, with its test that a certificate proves a
  theorem, and its check of a development gives the encoding of the
  state {name}`Geb.FreeTopos.Internal.checkConvDev` gives, at
  declarations with such certificates (`conversion_agree` of
  `GebTests/Prototypes/FreeTopos/Agreement.lean`). The provers and the
  tactics written in Geb construct the encodings of the certificates the
  Lean provers and tactics construct
  (`GebTests/Prototypes/FreeTopos/Agreement/Provers.lean`,
  `GebTests/Prototypes/FreeTopos/Agreement/Tactics.lean`): a reduction
  that names its step is the reduction that computes a derivation, whose
  agreement `GebTests/Prototypes/FreeTopos/Agreement/Prove.lean` proves,
  followed by the replacement of a derivation past the bound by the step
  (`dSize_eq`, `stepped_eq`, `normalizeC_eq`, `evalC_eq`), and a
  step's rules are encoded as they are before their preparation. The
  reduction at the
  data of a step agrees with the machine in Lean at the representations
  (`machineRun_agrees`), so that the function the emitted Lean binds to
  it, and the function that runs both, are the reduction written in Geb
  at every argument (`machineRun_accel`, `machineRun_shadow`), and so
  the loaded program's reduction (`machineRun_agree` of
  `GebTests/Prototypes/FreeTopos/Agreement.lean`).
  `GebTests/Prototypes/FreeTopos/ConversionMirror.lean` tests the
  evaluation, the test of readiness, the machine within each depth of
  recursion below a bound, the checker's steps of the machine and the
  check of a development against Lean's at the library's arithmetic, and
  the function bound to the reduction against the reduction written in
  Geb, with the reading of the encoded data on which the binding
  depends.
* `GebBench/Prototypes/FreeTopos/MachineMirror.lean` measures the time
  the two checkers take to accept a step of the machine at each side of
  the equation of a product and its value's numeral (step 2 below).

#### The order of the remaining steps

1. The datatype language's completion
   ({ref "datatype-completion"}[The datatype language's completion]),
   which precedes substantial authoring in Geb: complete.
2. The acceleration of the environment machine: complete. The machine
   written in Geb does not keep the time of the machine in Lean: the
   library's conditional takes its branches as arguments
   ({name}`Geb.FreeTopos.Translation.condT`), so the machine written in
   Geb, which computes a delayed value where it builds the node, reduces
   both, and a recursion through the branches multiplies at each level.
   A delay by an abstraction is not available to the
   machine written in Geb: a value is a tree, which holds no function,
   and a delayed value computed where it is read is computed at the
   reader's depth of recursion, where the machine's is computed at the
   depth of the step that built it, so that the two differ where a depth
   is exhausted. The time is kept by an acceleration
   ({ref "speed-and-second-host"}[Speed and a second host]): the
   reduction at the data of a step, every argument a tree (`machineRun`
   of `bootstrap/free-topos/conversion.geb`), is bound in the Lean the
   compiler emits to the machine in Lean at the trees that represent the
   checker's data
   ({name}`Geb.FreeTopos.Internal.Accelerate.machineRun`), which is that
   reduction at every argument by the agreement of the two machines
   (`machineReduce_eq` of
   `GebTests/Prototypes/FreeTopos/Agreement/Machine.lean`,
   `machineRun_accel` of
   `GebTests/Prototypes/FreeTopos/Agreement/Conversion.lean`). In one
   run of `GebBench/Prototypes/FreeTopos/MachineMirror.lean` on one
   machine, at the equation of the product of a factor with itself and
   its numeral, at the factors 1, 3, 7 and 15: the checker in Lean
   accepts it in 0.4, 0.7, 1.2 and 3.8 milliseconds; the reduction
   written in Geb, with no function bound to it, reduces its two sides
   in 5.8, 10, 199 and 2312, thirteen or more times longer for each bit
   of the factor past the second; and the checker written in Geb, its
   reduction bound, accepts it in 6.5, 5.4, 5.5 and 15, and at the
   factor 4095 in 54 against 51 in Lean. The bound reduction reads the
   encoded constants, entries and term at each step, about 5
   milliseconds of a check of two steps at that development, which a
   reading kept between the steps of one certificate would remove.
3. The naming of the steps by the provers and the tactics, in Lean and
   in Geb together: complete. A
   prover or a tactic that returned the derivation a reduction computes,
   as {name}`Geb.FreeTopos.Tactics.byMode` returned those
   {name}`Geb.FreeTopos.Internal.eval` computes, returns the step that
   names the reduction with its rules, its fuel and its depth where that
   derivation has more nodes than a bound
   ({name}`Geb.FreeTopos.Internal.stepBound`), and the derivation
   otherwise ({name}`Geb.FreeTopos.Internal.stepped`), and
   `GebTests/Prototypes/FreeTopos/Agreement/Provers.lean` and
   `GebTests/Prototypes/FreeTopos/Agreement/Tactics.lean` prove that the
   provers and the tactics written in Geb construct exactly the Lean
   ones' certificates. The bound is there because a step is checked by
   performing its reduction, which traverses the whole term and tries
   its rules at each node, where a derivation is checked along its
   rewritings alone, and it is above the nodes of every derivation the
   reductions of the stored developments compute, whose certificates so
   hold derivations (step 4). The proof-source runner
   (`bootstrap/authoring.geb`) checks and replays by the check of
   certificates, and its certificates name a theory of their own
   (`free-topos/conversion/v1`), a certificate or a cache of the
   derivations' theory (`free-topos/base/v1`) being read as one of it
   with no step; the derivations of a cache and of a
   certificate carried to a changed program are read with the entries
   their steps' rules cite renumbered and the definitions those rules
   unfold at their places (`recite`, `transportRule`). In Lean and Geb the
   `byMachine` tactic tests the join of two `machine` steps with the conversion checker.
   The `machine` script of proof profile 9 selects it for an equation, with a depth
   bound, definitions to keep folded and rules for rewriting. The automatic searches
   use the prover's compiled reduction ({name}`Geb.FreeTopos.Internal.evalFast`).
   The `literals` script of proof profile 10 selects {name}`Geb.FreeTopos.Tactics.byLiterals`.
   It reduces the two sides with the evaluated library definitions kept folded, which computes
   the labels of a translated kernel primitive's arguments. It emits a literal step for a closed
   arithmetic expression and lifts steps at subterms through the base checker's congruences,
   including a step at the label of a leaf. The development proves the rebuildings and the bit
   equations, then records readiness at the first equation before the script's certificate.
   The `lazy` script of proof profile 11 selects {name}`Geb.FreeTopos.Tactics.byLazy`, which
   reduces each side lazily ({name}`Geb.FreeTopos.Tactics.lazyRed`): it reduces the side to its
   weak head normal form, and where that form is a fold blocked on a datum whose normal form is
   closed and differs from it, it cuts in their equation, proved by reducing the datum, as a
   hypothesis that rewrites the datum, so that the fold selects its case before the cases are
   reduced, and resumes from that form. The right side is reduced under the left side's cuts,
   and the two reductions are joined where they reach one normal form.
4. The stored certificates: their encoding and their measurement
   complete, and the certificates kept at derivations.
   `GebTests/Prototypes/FreeTopos/Stored.lean` encodes terms, the rules
   of the certificates and declarations as trees of natural numbers
   (`convRuleData`, `convRuleOf`, `internConvDecl`): the base checker's
   rules, the prover's rules ({name}`Geb.FreeTopos.Internal.NormRule`),
   the depths ({name}`Geb.FreeTopos.Internal.Depth`), the steps `norm`,
   `eval`, `applyMatch`, `lit` and `machine`, and the declaration
   recording readiness. The prover's rule `thmAt` holds the matching of
   a theorem's left side prepared beforehand, a function, which no store
   holds: a stored certificate names the rule `thm` with its index and
   objects, and the check prepares the matching where it computes the
   step. Each stored development is checked from no entries
   (`GebTests/Prototypes/FreeTopos/Certified/Basic.lean`), so a
   development that evaluates at literals proves the rebuildings and the
   equations, and records their readiness, before its first step of
   evaluation, and its steps name the index of the first equation. The
   searches write the certificates (`generate` in
   `GebTests/Prototypes/FreeTopos/StoredWriter.lean`). The modules of
   `GebTests/Prototypes/FreeTopos/Certified/` check them by axioms decided
   by the evaluator (`GebMeta.evaluationAxiomModules`). At the provers' bound a
   certificate holds no step, and the modules read it as a derivation
   and check it by the base checker, whose check of a derivation takes
   less than the conversion checker's
   ({ref "measurements"}[The measurements]). Measured by `Rules.lean`, their
   derivations have 130542831 nodes, 130042012 of them in 168114
   rewritings, the largest of 5015696; of the rewritings, 149216 have
   fewer than 128 nodes and 556142 nodes in all, and 8702 have 1024 or
   more and 125603391 in all. The certificates were generated and
   checked at two lower bounds. With every reduction that rewrites named
   by its step they have 704760 nodes, one in 185, against the
   projection of about one in ninety at the first measurement: the
   rewritings have 203941, 29214 of them steps `eval` and 365 steps
   `norm`, the tables of distinct nodes the certificates' text stores
   1185874 entries against 2798399, and the text 23.8 megabytes against
   41.2. At a bound of 1024 nodes they have 4979671 nodes, one in 26,
   8730 of them steps `eval`, the tables 1546294 entries, and the text
   26.0 megabytes. What the text holds at either is mostly the terms the
   rules name, the instances of the theorems applied most of them,
   1000773245 and 1006687912 nodes counted as trees against 1215829456.
   At both bounds the checks take longer than the checks of the
   derivations, on the modules of the datatype language's soundness
   measured from 1.7 to 9.6 times with every reduction a step and from
   1.4 to 6.1 at the bound of 1024, the most where the reductions
   rewrite little of a large term
   ({ref "measurements"}[The measurements]). Timed at each of their
   sites against the derivation it replaces, a step, with its rules cut
   to those the derivation applies or not, makes the checks longer at
   every bound below one above every derivation, absolute or relative to
   the size of the term reduced
   ({ref "measurements"}[The measurements]), so the provers' bound is
   fixed above the stored developments' derivations, and their
   certificates are those of derivations. A lower
   bound is followed by `scripts/certificates.sh regen`, and by the
   check of the certificates by the conversion checker in those modules,
   which read them by `convDeclsOfText`.

#### The questions that remain open
%%%
tag := "conversion-open"
%%%

* The machine of a host without Lean. The acceleration gives the Lean
  the compiler emits the time of the machine in Lean (step 2 above); a
  host without Lean runs the machine written in Geb, at the time
  measured there, or supplies a machine of its own. The alternative
  that keeps the time in the Geb source makes the machine's delayed
  values entries of a store threaded through the evaluation, in Lean
  and in Geb alike, with the soundness proved of that machine. Whether
  it is written is decided with the second host, after the bootstrap
  ({ref "speed-and-second-host"}[Speed and a second host]).
* The time of a step. The steps `norm` and `eval` compute the prover's
  reduction for its result alone
  ({name}`Geb.FreeTopos.Internal.evalR`), by the reduction the compiler
  runs in place of the prover's, so that a step takes the reduction's
  time: its traversal of the term, its rewriting by substitution and its
  trial of the rules at each node. The base checker checks the
  derivation the reduction computes along the derivation's rewritings
  alone, and takes less, many times less where the reduction rewrites
  little of a large term ({ref "measurements"}[The measurements]). The
  provers' bound ({name}`Geb.FreeTopos.Internal.stepBound`) trades the
  two: each derivation a step replaces leaves the certificate and adds
  to the check, at both bounds measured (step 4 above), and the stored
  certificates are kept at derivations. A step that names only the
  rules its reduction applies, so that the check tries no other at a
  node, does not take the time of the derivation's check: for
  derivations of 100 nodes or more it takes 2.3 to 3.8 times as long,
  since its reduction still traverses the whole term; and a bound
  relative to the size of the term reduced takes no less time than the
  absolute bound that keeps the same nodes
  ({ref "measurements"}[The measurements]). A step checked in the time
  of its derivation would need a reduction that does not traverse the
  parts of the term it leaves unchanged, which changes the provers and
  their bound, and neither the checker nor its soundness.
* The reach of the step of the machine. The step `machine` reduces by
  the environment machine; on the product of numerals of six decimal
  digits, in one run of the bench, the base checker takes 27.1 seconds,
  the step `eval` 18.8 and the step `machine` 0.179
  ({ref "measurements"}[The measurements]). The machine normalizes under
  abstractions and the steps of folds, so that two sides whose normal
  forms differ only in a fold's step are joined. The `machine` script requests this join.
  For the equation of the product of 127 with itself and 16129, the certificate written by
  `geb-author prove` for the `pair` example program occupies 13,814 bytes with
  `(machine 256)` and 25,419 with `(reduce full)`. The translation of a development's derivations
  ({name}`Geb.FreeTopos.Internal.devByMachine`) replaces each join that
  the machine also joins by two steps of the machine. On the
  certificates of weakening, of substitution and of the expansion's
  identity, in one run of the bench, it replaces joins in 51 of 68, 62
  of 83 and 43 of 49 theorems, the certificates' text shorter by 31, 22
  and 31 percent, while the checks take 4.0, 10.1 and 5.4 seconds
  against 6.0, 15.3 and 5.0, and the translation takes 15, 26 and 4
  minutes. The base checker's time is divided among its rules in
  {ref "measurements"}[The measurements]. A join whose rewritings cite
  neither a theorem nor a hypothesis is replaced by steps that unfold
  every definition but those the rewritings' results apply. A join whose
  rewritings cite them, each from its left side to its right, is
  replaced by a step at each side that unfolds the definitions that
  side's rewriting unfolds and rewrites by the theorems and hypotheses
  it cites, at the roots of its normal form, innermost first. Such a
  step applies a rule and unfolds a definition wherever the normal form
  reaches it. No stored certificate is translated.
* The time of the translation. It grows with the machine's fuel: on the
  certificate of weakening, at fuels of 32, 96 and 4096, the translation
  takes 3.9, 19 and 149 times the base checker's time in the same run,
  while its text is shorter by 5 percent at the last than at the first.
  Its time is not divided among the theorems, and whether a cycle of
  rules, whose rewriting only the fuel ends, accounts for it is not
  known.
* The check of the expansion's identity. Why it is not shortened as the
  checks of weakening and of substitution are is not known; the times of
  the checks are not divided among the theorems.
* The theorems the translation leaves with their derivations. They are
  not divided among those with no join, those with a join the machine
  does not join, those with a rewriting that cites a rule from its right
  side to its left, which the translation does not replace, and those
  whose translation the conversion checker does not accept.

### The base checker's evaluation
%%%
tag := "base-checker-evaluation"
%%%

The base checker as Lean's compiled code evaluates it differs from the
checker written in Geb in two respects, each proved not to change what
it decides ({ref "checking-cost"}[The cost of checking]):

* It infers a term's type by a fold that computes the type alone
  ({name}`Geb.FreeTopos.Internal.typeOf`), proved to be the type the
  term's compilation to the combinators computes
  ({name}`Geb.FreeTopos.Internal.typeIn_eq_compile`), where the checker
  written in Geb takes the second component of the compilation
  (`typeIn` in `bootstrap/free-topos/derivation.geb`). The fold is
  compiled as one over the children's types alone
  ({name}`Geb.FreeTopos.Internal.typeOf_eq_typeOfFast`), which does not
  rebuild the term at each node, and the substitution of no objects as
  the identity ({name}`Geb.PartialHorn.subst_eq_substFast`). Its
  comparisons are compiled likewise: the parts of a type are read from
  the label of its former
  ({name}`Geb.FreeTopos.Internal.prodParts_eq_prodPartsFast` and its
  analogues), a type is tested by a fold that does not rebuild its
  subtrees ({name}`Geb.FreeTopos.Internal.isTy_eq_isTyFast`), and the
  equality of trees is decided over the indices of the children
  ({name}`Geb.PartialHorn.instDecidableEq_eq_decEqFast`).
* It weakens a hypothesis past the binders a congruence enters where a
  rewriting by the hypothesis reads it, rather than every hypothesis at
  each congruence under a binder (`childCtxs` in `derivation.geb`), and
  that hypothesis alone
  ({name}`Geb.FreeTopos.Internal.rootStepK_eq`). The
  checker that does so ({name}`Geb.FreeTopos.Internal.checkFast`) is
  proved equal to {name}`Geb.FreeTopos.Internal.check`
  ({name}`Geb.FreeTopos.Internal.check_eq_checkFast`), and the attribute
  `csimp` replaces the one by the other in compiled code.

Every compiled evaluation of {name}`Geb.FreeTopos.Internal.check` has
both: the checks of the stored certificates by `evaluation_axiom`, in
`GebTests/Prototypes/FreeTopos/Certified/`, whose
evaluator calls the library `Geb` compiled; the checks of developments
by {name}`Geb.FreeTopos.Internal.checkDev`; the searches of
`geb-certify`; and the benches of `geb-bench`. So does every compiled
evaluation of the conversion checker
({name}`Geb.FreeTopos.Internal.convCheck`), whose steps `base` apply the
step of the base checker's fold
({name}`Geb.FreeTopos.Internal.checkStep`) to their children's results:
the attribute `csimp` replaces it by
{name}`Geb.FreeTopos.Internal.convCheckFast`, whose steps `base` are
those of {name}`Geb.FreeTopos.Internal.checkFast`, proved equal to it
({name}`Geb.FreeTopos.Internal.convCheck_eq_convCheckFast`). Two
evaluations do not:

* The kernel's reduction of the checker, by `decide` or by `rfl`, which
  unfolds the definition rather than calling the compiled code; it has
  the inference of a type alone, which is the definition, and not the
  weakening where a rewriting reads it.
* The checker written in Geb, whose agreement with the Lean checker
  passes through {name}`Geb.FreeTopos.Internal.typeIn_eq_compile` and is
  an agreement with {name}`Geb.FreeTopos.Internal.check` as it is
  defined.

During the bootstrap the checker written in Geb checks no stored
certificate: its agreement is proved, and the Lean checker checks. Its
time bears on a host or a backend without Lean, which runs it
({ref "the-next-phase"}[The next phase]), and on any check that runs the
loaded program. Its transcription of the two, in order:

1. Complete. `typeOf` in `bootstrap/free-topos/language.geb`, the
   paramorphism of {name}`Geb.FreeTopos.Internal.typeOf`, and `typeIn` in
   `derivation.geb` by it, reading the parts of a type from its
   former's label and testing a type by a fold that does not rebuild its
   subtrees, as the compiled inference does; the equality of trees is
   the kernel's primitive `equal`. Its step takes the list of the
   children's results apart once, and composes the children's types at
   an application of a definition into one function of the context, so
   that it reads no list of functions twice, and the elementary-affine
   search accepts it with a decoration per use
   ({ref "interaction-net-affine-certificates"}[Elementary-affine
   certificates]). Its agreement with
   {name}`Geb.FreeTopos.Internal.typeOf`, at every encoded input
   (`typeOf_eq` in `GebTests/Prototypes/FreeTopos/Agreement/Language.lean`),
   replaces the agreement through the compilation in
   `GebTests/Prototypes/FreeTopos/Agreement/Derivation.lean`, whose
   statement of `typeIn` is unchanged.
2. Complete. The rewriting of {name}`Geb.FreeTopos.Internal.checkFast`
   in `derivation.geb`: the weakening by a number of binders
   (`weakenBy`), the children's contexts with the number of binders each
   adds (`childBinders`, `congBinders`), the rewriting at the root by an
   equation among the hypotheses weakened alone (`rootStepK`), and the
   rewriting at that number, from which the proving reads the children's
   rewritings at none. Its agreement with that rewriting (`check_fast_eq`
   in `GebTests/Prototypes/FreeTopos/Agreement/Derivation.lean`),
   composed with {name}`Geb.FreeTopos.Internal.para_fastStep`, gives the
   agreement with {name}`Geb.FreeTopos.Internal.checkDev` as before.

Each changes the program that `GebMirror.Metalogic` mirrors, so the
mirror is emitted again (`scripts/bootstrap.sh`) and its loading checked
in both loading modes. The prover and the tactics written in Geb infer
types by `typeIn` as well, as the Lean prover does, so the first changes
their time and not the certificates they construct, and their agreements
(`Agreement/Prove.lean`, `Agreement/Provers.lean`,
`Agreement/Tactics.lean`) rest on the agreement of `typeIn`. The first
writes its fold, and the rewriting of `check`
that follows the second writes `check`, in forms the elementary-affine
search accepts
({ref "interaction-net-affine-certificates"}[Elementary-affine
certificates]).

The prover's reduction as compiled differs likewise from the prover
written in Geb (`bootstrap/free-topos/prove.geb`), and is proved equal
to the reduction as it is defined
({name}`Geb.FreeTopos.Internal.eval_eq_evalFast`), which the attribute
`csimp` replaces by it in the searches of `geb-certify` and in every
other compiled evaluation: it weakens the hypotheses where a rule reads
one, as {name}`Geb.FreeTopos.Internal.checkFast` does, tries at a node
only the rules whose left side's root may have the node's label, and
compares a term with an equation among the hypotheses by a fold of the
equation's left side computed once, without building its weakening. The
derivations it constructs are those of
{name}`Geb.FreeTopos.Internal.eval`, so the certificates and the
agreement of the provers written in Lean and in Geb are unchanged.
Complete: its transcription in `prove.geb`, the reduction under
weakened hypotheses (`evalK`, as {name}`Geb.FreeTopos.Internal.evalK`)
by a rewriting at the root that tries the rules of an index by the keys
of their roots' labels (`indexRules`, `ruleBucket`) and compares a term
with an equation among the hypotheses by the fold of its left side
(`isRename`, `prepareHyps`). Its agreement at every encoded input
(`evalD_eq` in `GebTests/Prototypes/FreeTopos/Agreement/Prove.lean`)
relates its rewriting at the root to the rewriting by the rules under
the hypotheses weakened, by {name}`Geb.FreeTopos.Internal.tryRuleK_eq`
and {name}`Geb.FreeTopos.Internal.tryRule_eq_none`, and composes the
reduction's agreement with {name}`Geb.FreeTopos.Internal.evalK_eq`, so
that `Agreement/Prove.lean` states the agreement with the Lean prover as
it is defined. Like the checker's, it changes the mirrored program, and
its time bears only on a run of the loaded prover.

The automatic searches compute the derivations their certificates keep,
each within the provers' bound. An explicit `machine` script searches by the
environment machine ({name}`Geb.FreeTopos.Internal.machineReduce`), which computes
a result alone, and names its steps in the certificate
({ref "conversion-continuation"}[Completing the checker with a step of
conversion], step 3). The
compiled reduction above brings every search within minutes
({ref "measurements"}[The measurements]), so no search waits on that
step, and the time that remains in a search is stated in
{ref "searches-remaining"}[The searches' remaining time].

## What self-compilation establishes

Fix the compiler's source closure `S`, its target, its options, its
dependencies, and the host build `H`, which is the identity while the
target is the image and Lean's build once the compiler emits Lean. Let
`B` be the elaborator written in kernel S-expressions and run by the
Lean evaluator.

```
C1 = H(B(S))
C2 = H(C1(S))
C3 = H(C2(S))
```

The target artifacts must agree, `B(S) = C1(S)`, and that one comparison
suffices while the target is the image or Lean source. The host build
is then applied to identical bytes, `C2 = H(C1(S)) = H(B(S)) = C1`, so a
comparison of executables tests only whether the host build is
reproducible, a property of Lean and Lake rather than of Geb, and is
checked separately if at all. GCC compares the object files of its
second and third stages because its target is machine code; a compiler
whose target is the source of another compiler compares that source.
Lean compiles a program to C, which the toolchain's C compiler
compiles and links; neither the C nor the executable is one of Geb's
artifacts. Maps are ordered explicitly, and timestamps, random
identifiers and absolute paths are excluded from every artifact that
carries identity. Bytes are compared, not digests. A change of `S`, of
the options or of a dependency starts a new test.

A fixed point does not prove the compiler correct, prove the checker
sound, or remove the host's runtime from the trusted base; the Lean
proofs and the independent route remain. Self-hosted here means that
Geb's implementation is written in Geb and compiled by Geb; a native
backend without Lean is a separate milestone.

## Comparing builds

Another builder compares its artifacts with the committed ones by
digest. The image and the emitted Lean are functions of the source and
the pinned toolchain, so every builder's must agree; executables are
not compared, by the previous section. Git names each committed file by
the digest of its contents, SHA-1 in the default object format, and a
signed commit or tag signs the tree of those digests; a builder who
regenerates the artifacts in a checkout compares them by the status of
the working copy, or compares a file's `git hash-object` with the blob
the tree names. An artifact published outside the repository is
accompanied by a manifest of SHA-256 digests signed with the key that
signs commits, by `ssh-keygen -Y sign` when that key is an SSH key.
GNU Guix compares builds the same way:
[`guix challenge`](https://guix.gnu.org/manual/en/html_node/Invoking-guix-challenge.html)
compares the digest of a locally built item with the digests that
substitute servers publish and reports each mismatch.

The digests of {ref "content-identity"}[Content identity] give
definitions an identity across edits; they
are not needed for this comparison, since the image is a canonical
serialization without sharing and the digest of its bytes identifies
the bundle. A table of them, one per definition, would locate a
mismatch at a definition, where the digest of a file reports only that
the files differ.

{includeLiterate "." Geb.Prototypes.Kernel.Basic "The kernel" (level := 1)}

{includeLiterate "." Geb.Prototypes.Kernel.Reader "The kernel's readable syntax" (level := 1)}

{includeLiterate "." Geb.Prototypes.Kernel.Image "Bundles and images" (level := 1)}

{includeLiterate "." Geb.Prototypes.Kernel.Command "The kernel's host driver" (level := 1)}

{includeLiterate "." Geb.Prototypes.Kernel.Subst "Substitution in kernel terms" (level := 1)}

{includeLiterate "." Geb.Prototypes.GoedelT.Equations "Gödel's T over rose trees" (level := 1)}

{includeLiterate "." Geb.Prototypes.Bootstrap "A computation-certificate prototype" (level := 1)}
