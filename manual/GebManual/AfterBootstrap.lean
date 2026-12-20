/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import VersoManual
public import GebManual.Bibliography
import Geb.Prototypes.Kernel
import Geb.Prototypes.Affine
import Geb.Prototypes.InteractionNet
import Geb.Prototypes.FreeTopos

/-! # After the bootstrap chapter

The work that follows the bootstrap of Geb, in the order of its
priority: what each item constructs, what it depends on, and the
section of the bootstrap chapter whose design it continues.
-/

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "After the bootstrap" =>
%%%
tag := "after-the-bootstrap"
%%%

The bootstrap is complete ({ref "bootstrap"}[Bootstrapping Geb]); this
chapter orders the work that follows it. Each item names what it
constructs and the section of the bootstrap chapter whose design it
continues, where its contract and its dependencies are stated. The
sections below are in the order of priority, and the items within a
section in the order of their dependencies, an item listed before those
that wait on it:

1. the slow checks, the last condition of the bootstrap's end point that
   a run on the hosted runners does not yet meet;
2. the remainders of the further requirements, which bear on every
   program written in Geb from the bootstrap on;
3. the Geb-native refinement search, which retires the experiments with
   Canonical;
4. the soundness of the datatype language at every source and the proofs
   of the steps the verification boundary leaves tested;
5. the languages written in Geb over the metalogic, and the mathematics
   the repository formalizes in Lean, written again in Geb;
6. the hosts and machines other than Lean's, the bootstrap's end point
   excluding them by the decision on its scope.

Every item of the sections after the first is written in Geb, and each
of its proofs is made in the metalogic, a proof about programs being
about their translations ({ref "logic"}[The logic]), unless the item
names another host.

# The slow checks
%%%
tag := "post-slow-checks"
%%%

The bootstrap's end point requires the workflow `slow-checks.yml` to
pass ({ref "bootstrap-end-point"}[The bootstrap's end point]). The
workflow proves each root of `bootstrap/proofs/` on a hosted runner, a
job to a root, and resumes a development from the proof caches that its
earlier runs keep as artifacts (`scripts/proofs.sh --cache`,
`docs/rules/ci-and-workflow.md`). A job is bounded by the runner's six
hours and its memory, sixteen gigabytes. The root
`datatype-program-closed.proofs.geb` imports the other documents of the
datatype language's soundness, and is proved a document at a time, a
stage to a document, each stage resuming from the cache of the stages
before it. In one run of `scripts/proofs.sh` without kept caches, on
one Linux host, its proof took 990 minutes and the replay of its
certificate 166, within the 310 minutes of the workflow's step; and,
on the same host, the stage of
`datatype-case-sound.proofs.geb` reached a resident memory of 15.0
gigabytes, beyond what a hosted runner leaves to a job. The memory is
held by the decoded cache, whose image format shares no subtrees, and by
what the resumption builds from it.

The item is complete when the workflow passes on a revision of `main`.
It is met by one of:

* holding less of the cache at once, or a format of the cache that
  shares the subtrees it repeats, so that every stage fits a hosted
  runner's memory;
* a runner of the repository's own, with the memory and the time a stage
  takes.

The reuse of a cache across versions of a proof document, which checks
the theorems it reuses, and the time of the workflow's steady state, a
replay of every root's certificate from its kept cache, are measured
with it.

# The further requirements' remainders
%%%
tag := "post-further-requirements"
%%%

Each remainder below is what the contract of one of the further
requirements ({ref "further-requirements"}[Further requirements]) leaves
after the bootstrap, or what a section of the plan leaves of the
authoring tools. None is information that a source supplies, so that no
program written during the bootstrap is rewritten for it. In the order
of priority:

1. Certificates in envelopes (schema and feature versions). The
   certificates of `bootstrap/certificates/` are tables of numbers that
   name no format and no theory
   (`GebTests/Prototypes/FreeTopos/Stored.lean`); each is replaced by a
   certificate in the envelope `GebHost/Authoring.lean` writes, naming
   its format, its theory, the profile of its document and its compiled
   program, as its development is stated in a proof document.
2. The migration of stored and quoted values of datatypes of code
   (persistent data, reflection): how a quoted value of a datatype of
   code, or such a value stored outside the program, migrates when the
   datatype's declaration or the kernel's labels change. The migration
   of a saved value of an ordinary datatype is the precedent
   ({ref "downstream-authoring"}[A Geb library and its downstream
   application], step 6).
3. Atomic updates of several artifacts and persisted drafts (editing
   and recovery): a certificate, an image and emitted Lean written in
   place of their predecessors at once, as a record is, the readable
   parts of a text that does not read kept as a draft, and the drafts
   distinguished from accepted programs. These wait on their consumers,
   a store that publishes coordinated updates or an editor service that
   persists drafts.
4. Reports of the exhaustion of case-split budgets (performance and
   limits): a search step other than `normalize` and `reduce` that
   exhausts its case-split budget is reported as exhausting it, distinct
   from a step that fails.
5. Richer literate pages ({ref "documentation"}[Documentation]):
   navigation across the pages of a development, and prose at the level
   of expressions as well as of declarations.
6. The correspondence of the names of bound variables and of comments
   through module and datatype elaboration
   ({ref "definitions-and-images"}[Definitions and images]), which the
   annotation table keeps for kernel declarations.
7. A theorem proved once over a module's parameters and instantiated by
   application at each import, where the metalogic's type variables
   translate sort parameters
   ({ref "proposition-parameters"}[Propositions as module parameters]),
   in place of a proof at each instance.
8. The requests to write the standard output, to read the standard
   input and to list a directory, each with its first consumer, while
   the protocol's version is `0`
   ({ref "files-editions"}[Files, editions and the host boundary]).
9. Published references by digest, with the freezing of the
   identity-bearing payload and of the format of identifiers, when
   durable identifiers are published
   ({ref "content-identity"}[Content identity]); they wait on a store.
10. A general Language Server Protocol interface and tree-sitter support,
    each waiting on a client that needs it; the editors reach the
    host's checks through `geb-author check` until then
    ({ref "editing"}[Editing]).

# The Geb-native refinement search
%%%
tag := "post-refinement-search"
%%%

The Geb-native refinement search
({ref "search-synthesis"}[Search and synthesis]) is refinement over
Geb's terms and derivations, with contextual metavariables and
suspended constraints, its checker the checker of holes in its
suspending form, which the bootstrap writes, and its grammar of heads
and rules informed by the measurements of the language as a signature
of the Logical Framework. It is the lasting implementation of the
search that Canonical serves in experiment during the bootstrap, and
Canonical is removed when everything done or planned with it is
writable by it (`TODO.md` § Triggers). The measurements of Canonical's
search that inform it are those of
{ref "search-synthesis"}[Search and synthesis].

# The soundness and the verification boundary
%%%
tag := "post-soundness"
%%%

The proofs that carry correctness through the whole path that runs a
program, and the checkers that shorten them:

* First, the datatype language's soundness of every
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
* The admission of stronger checkers in the metalogic, each checker's
  relative soundness, proved in Lean during the bootstrap, proved again
  about the checkers written in Geb
  ({ref "metalogic-and-checker"}[The metalogic and its checker]).
* The checker of the shared certificates, admitted by unsharing, which
  speeds the developments of the combinators' certificates
  ({ref "the-next-phase"}[The phase of the client]). The bootstrap
  required it only if measurement showed the checking or storage of
  cached certificates to need it, and no measurement did, so it is an
  early item here.

# The languages and the mathematics written in Geb
%%%
tag := "post-languages"
%%%

The languages written over the metalogic, in the order of their
dependencies, and then the mathematics the repository formalizes in
Lean, written again in Geb:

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
* The unfolding of certificates of the definitional extension
  ({ref "definitional-extensions"}[Definitional extensions and shared
  certificates]).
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

# Hosts and machines
%%%
tag := "post-machines"
%%%

The hosts and machines other than Lean's, with the typing that serves
them. The bootstrap's end point excludes them, by the decision on its
scope ({ref "bootstrap"}[Bootstrapping Geb]), and they
follow every section before this one. Parts of them are constructed, as
prototypes. Among the items, the comparison of machines precedes the
second host and the interaction-net target:

* The interaction-net arm of
  {ref "choice-of-machine"}[the choice of machine]. The bootstrap
  constructs its first stage, a kernel program's interaction system, duplicating no λ-value,
  with a sequential reducer in Lean, by which every accepted closed
  program from trees to trees reaches a normal configuration whose
  read-back is its denotation; and the finite-net representation,
  confluence across schedules and graph-runtime refinement, which are
  boundary-preserving renaming, commuting reductions, and executable
  graph reduction proved to compute the denotation of every accepted
  closed tree-to-tree program. What follows it: the first-stage
  benchmark harness, the benchmark programs run through the first stage's graph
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
  later, elementary affine logic without the exemption. The bootstrap
  constructs the search with z3, `scripts/eal/eal.py`, with a decoration per use of a
  definition and the certificates it writes; the checker specified in
  Lean, {name}`Geb.Affine.check`; the checker written in Geb,
  `bootstrap/affine.geb`, proved in Lean to agree with it; the search
  written in Geb, `bootstrap/affine-search.geb`, whose verdicts agree
  with those of the search with z3; and the rewriting of the definitions
  the searches rejected in the sources proper to the metalogic, but for
  the conversion checker's step at the application of a theorem.
  What follows it: that step; the rewriting of the definitions the searches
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
* A backend without Lean, a milestone separate from the bootstrap (the
  section on what self-compilation establishes).
* A host in the browser, for the tutorial's exercises
  ({ref "tutorial"}[Tutorial]): a page that runs `geb-author`'s checks
  and the examples of a program as a reader types it. The public Lean
  playground serves only fixed projects, and the seed imports mathlib, so
  the host is a self-hosted instance of the Lean playground with the
  repository's build, or the second host compiled to WebAssembly.

The machine of a host without Lean is among the questions the checker
with a step of conversion leaves open
({ref "conversion-open"}[The questions that remain open]), and is
decided with the second host.

## Continuing the interaction-net development
%%%
tag := "interaction-net-continuation"
%%%

The development continues after the bootstrap. Its next
proof-development milestone is stage 2, functions
represented directly in nets and copied only when closed. The
first-stage acceptance ({ref "choice-of-machine"}[The choice of
machine]) is met; there is no remaining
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

### Stage 2: closed-function nets
%%%
tag := "interaction-net-stage-two"
%%%

The settled semantic requirement is the closed-reduction discipline
of {ref "choice-of-machine"}[The choice of machine]: λ-values occur in
the net, and copying a function is permitted only once it is closed.
The first-stage compiler remains the executable reference, with its
defunctionalized closures and repeated work under copies. Stage 2
requires neither elementary-affine typing nor an optimal-sharing
theorem. Its target covers the kernel's higher-order programs, including
its primitives, recursors and loaded globals, with observable results at
trees as in the first-stage adequacy theorem.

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

### Reusable proofs and implementation constraints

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

### Parallel work and later stages

The first-stage benchmark harness is an independent development task.
Use the kernel S-expression programs and measurements specified in
{ref "choice-of-machine"}[The choice of machine], comparing every result with the denotation.
Begin with representative folds, copying and higher-order applications
through {name}`Geb.InteractionNet.Kernel.graphRun`; retain the full
cross-machine comparison as the acceptance condition of the comparison
of machines. Run heavy measurements one at a time. The comparison uses
stage 1 and need not wait for stages 2 or 3. Its schedule is after the
bootstrap and before the second host: kernel-term images and the Lean
evaluator support the bootstrap on the first host.

The other separate task is the elementary-affine decorations: the
per-use inference, the rewriting of folds and the certificate checker
({ref "interaction-net-affine-certificates"}[Elementary-affine
certificates]). These prepare stage 3 alongside the stage-two net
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
discipline and label-indexed family semantics of
{ref "choice-of-machine"}[The choice of machine]; checking a
returned certificate protects soundness but does not prove search
completeness. Stage 5, extracted realizers, waits on the extraction of
programs from proofs;
the question whether closed nets under application form a partial
combinatory algebra is still open. Neither stage is a prerequisite for
the recommended stage-two development.
