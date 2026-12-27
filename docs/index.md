# geb-mathlib documentation

<!-- START doctoc generated TOC please keep comment here to allow auto update -->
<!-- DON'T EDIT THIS SECTION, INSTEAD RE-RUN doctoc TO UPDATE -->

- [Directory structure](#directory-structure)
- [Design documents](#design-documents)
- [Implemented content](#implemented-content)

<!-- END doctoc generated TOC please keep comment here to allow auto update -->

## Directory structure

The repository is laid out narrow-and-deep, with one indexing
`.lean` file per directory.

- `Geb/` — root namespace, split between upstream-eligible and
  downstream-only content.
  - `Geb/Mathlib/` — content authored in mathlib's style and
    intended for eventual upstream extraction to mathlib4;
    imports from `Mathlib.*`, `Batteries.*`, and `Geb.Mathlib.*`
    only. Where those import rules leave no alternative,
    a module here may instead target Lean core or Batteries; that
    destination is open, per `TODO.md` § Upstream destination of
    core- and Batteries-targeted content.
  - `Geb/Cslib/` — content authored in Cslib's style and
    intended for eventual upstream extraction to Cslib;
    imports from `Mathlib.*`, `Batteries.*`, `Cslib.*`,
    `Geb.Cslib.*`, and `Geb.Mathlib.*` only.
  - `Geb/Prototypes/` — prototypes: constructions the language is
    to have, whose written form is not yet settled, and which are
    therefore not yet upstream-eligible; may import from
    `Mathlib.*`, `Batteries.*`,
    `Cslib.*`, `Geb.Mathlib.*`, `Geb.Cslib.*`, `GebLang.*`, or
    `Geb.Prototypes.*`.
- `GebTests/` — test library mirroring `Geb/`'s structure, with
  `GebTests/Mathlib/`, `GebTests/Cslib/`, and `GebTests/Prototypes/`
  subdirectories.
- `GebExperiments/` — experiments with the type inhabitation solver
  Canonical, which give it problems and check the terms it returns with
  Geb's checkers; no module of `Geb/` or `GebTests/` imports it, so a
  default build never fetches the solver.
- `manual/` — the Verso manual, whose chapters include literate
  modules from the libraries above by name (build and serve
  commands: `README.md` § Documentation).
- [editors/vscode/](../editors/vscode/README.md) — the Geb authoring
  profile's language configuration, TextMate grammar and editor fixtures.

The directory split denotes upstream eligibility; the
import-direction rules above are enforced by
`scripts/lint-imports.sh`, in the pre-push checklist and in CI.

## Design documents

- [definitions.md](definitions.md) — definitions as derived operations,
  recursive equation blocks, free-monad directions and cofree-comonoid
  vertices, the blocks that are definitions, and immutable content
  identities, with a Lean prototype and comparisons to Unison and Nock.
- [Value representation](../manual/GebManual/ValueRepresentation.lean)
  — a Verso manual chapter recording the design of the representation
  of rose trees of bitstrings: the requirements, the repository's
  encodings and recognizers, the literature on succinct, persistent
  and word-level trees, compiler data structures and
  interaction-calculus runtimes, the prototypes with their
  measurements, and ranked recommendations for self-hosting workloads.
- [Quotient polynomial functors and the density
  formula](../manual/GebManual/QuotientPRA.lean) — a Verso manual chapter
  relating the quotient presheaf polynomial functors of
  `Geb/Prototypes/QuotientPRA/` to the density formula: the quotient as the
  left Kan extension along the projection, the density formula as a quotient
  functor, initiality as a transfer of initial algebras, arities and
  transport, and identification across shapes compared with analytic
  functors and mathlib's `QPF`. Each claim is marked constructed, argued or
  conjectured, and the last section lists the constructions that remain.
- [Bootstrapping Geb](../manual/GebManual/Bootstrap.lean) — a Verso
  manual chapter recording the bootstrap, which is complete: a road map
  of the bootstrap, whose one host is Lean;
  Gödel's T over rose trees, the equational theory of kernel terms, whose
  checker is retired; and the metalogic, the free topos presented as the initial
  model of one partial Horn theory, with the Mitchell–Bénabou language,
  the translation of kernel programs into it, and the proofs about the
  compiler's components made in it, each with what it defines and
  proves, and the constructions, choices and measurements that fixed the
  metalogic's form; the decisions that fix the seed
  (values, the typed kernel, closed bundles and references, input and
  output), a survey of seed images, self-extending kernels, operational
  semantics, proof checkers for the free topos and content addressing,
  and the plan in phases with executable acceptance conditions and the
  statement of what self-compilation establishes.
- [After the bootstrap](../manual/GebManual/AfterBootstrap.lean) — a
  Verso manual chapter ordering the work that follows the bootstrap by
  priority: the slow checks, the further requirements' remainders, the
  Geb-native refinement search, the soundness at every source and the
  proofs of the verification boundary's tested steps, the languages and
  mathematics written in Geb, and the hosts and machines other than
  Lean's, the second host and the continuation of the interaction-net
  development among them.
- [Tutorial](../manual/GebManual/Tutorial.lean) — a Verso manual part
  introducing Geb by programs, a chapter to a topic: installation from a
  release or a checkout, a first program, trees and types, definitions
  and the recursors, lists, datatypes, modules and the library, notes and
  documentation, holes and search, programs that make requests, a first
  proof, the editors (VS Code, Neovim, Emacs and Helix), and the records
  of a development, with exercises whose solutions the manual checks.
- [bitstring-metalogic.md](bitstring-metalogic.md) — recognized and
  quotient types over bitstrings, syntactic proof checking, simultaneous
  polynomial-time and linear-space bounds, and single-step reduction.
- [concrete-syntaxes.md](concrete-syntaxes.md) — the concrete-syntax
  layer for the Geb abstract syntax tree: the round-trip laws, the
  annotation model, the content-addressing specification, the
  format-by-format evaluation, and the staging.
  `Geb/Prototypes/ConcreteSyntax.lean`,
  `Geb/Prototypes/CanonicalSExpr.lean` and
  `Geb/Prototypes/ReadableSExpr.lean` implement its first stage.
- [oitavem-logspace-soundness.md](oitavem-logspace-soundness.md) — a
  direct machine soundness proof strategy for Logs, using generated-word
  readers, logarithmic safe-recursion prefixes, and the existing
  logarithmic-space compiler infrastructure; includes proof obligations
  and implementation checkpoints.
- [ramified-recurrence-corecurrence.md](ramified-recurrence-corecurrence.md)
  — shared polynomial syntax for finite-word and stream function algebras,
  their finiteness and productivity guarantees, and the compilation and
  resource proofs needed to connect them.
- [reflective-polynomial-evolution.md](reflective-polynomial-evolution.md)
  — structural elimination for interaction nets, syntax observations in
  GSOS, effective reflection, and fairness; includes representation choices,
  existing formalizations, and implementation proof obligations.

## Implemented content

- [Interaction nets](../Geb/Prototypes/InteractionNet.lean) — a typed
  kernel compiler and sequential calculus, finite port graphs modulo
  boundary-preserving cell renaming, confluence and termination across
  graph schedules, and a verified partner-array runtime, whose endpoints'
  positions are read from offsets and an inverse table tabulated once for
  each enumeration of a net's ports, and whose cells surviving a
  contraction are numbered by their ranks. Textual execution
  refines graph reduction; every accepted closed tree-to-tree application
  terminates under every graph schedule and its normal result reads back
  the checked denotation. [Graph adequacy](../Geb/Prototypes/InteractionNet/KernelGraphAdequacy.lean)
  transfers these results to the executable runtime and loaded globals;
  [Bootstrapping Geb](../manual/GebManual/Bootstrap.lean) records their
  place in the choice of machine, and
  [After the bootstrap](../manual/GebManual/AfterBootstrap.lean) the
  development's continuation.
- `Geb/Prototypes/SuccinctTree.lean` — balanced-parenthesis block
  summaries, associative composition, prefix-sum recognition, and an
  equivalent accumulator scan. Its adjacent experiment directory
  contains the tested persistent Rust sequence prototype and the
  CPU, CUDA, and HVM4 microbenchmarks discussed in
  `manual/GebManual/ValueRepresentation.lean`.
- `Geb/Mathlib/Logic/Equiv/Basic.lean` — extensions of mathlib's
  `Mathlib/Logic/Equiv/Basic.lean`. `sigmaFstSectionElim` eliminates a
  function into a sigma type along a proof that it is a section of the
  first projection, producing a dependent function (the inverse
  direction of mathlib's `Equiv.piEquivSubtypeSigma`).
  `sigmaSubtypeEquiv` commutes a sigma with a fiberwise subtype;
  `arrowPEmptyEquiv` equates empty-valued function types across
  universes. `Equiv.arrowCongrLeftC` transports a function type, and
  `Equiv.piCongrLeftC` a dependent function type, along an equivalence
  of its domain. `Classical.choice`-free.
- `Geb/Mathlib/CategoryTheory/Grothendieck/` — the Grothendieck
  constructions for 1-functors and the functors between them.
  `Basic.lean` carries the covariant and
  contravariant Grothendieck constructions for 1-functors.
  `Grothendieck.functorToCat` packages mathlib's covariant
  construction as a functor to `Cat`. `GrothendieckOp F` is the
  covariant construction applied to the oppositization
  `F ⋙ Cat.opFunctor`; `CoGrothendieck G`, for `G : Cᵒᵖ ⥤ Cat`,
  is its opposite category — the contravariant Grothendieck
  construction, which mathlib states in a comment but implements
  only for pseudofunctors. Both carry constructor/destructor
  interfaces (`mk`/`base`/`fiber`, `homMk`/`homBase`/`homFiber`)
  using morphisms of `C`, with `rfl` round-trips, projections
  (`forget`), functoriality (`map`), and packaged forms
  (`functor` into `Over`, `functorToCat` into `Cat`). The source
  and test modules are listed in `GebMeta.classicalAllowedModules`
  because mathlib's `Grothendieck` and `Cat.opFunctor` are
  `Classical.choice`-dependent. `Functor/To.lean` and `Functor/From.lean`
  characterise the functors into and out of a Grothendieck construction, of
  either variance, by bundled data: `FunctorToData` (a base functor, a fiber
  object over each object, a fiber morphism over each morphism, and identity
  and composition coherence) and `FunctorFromData` (a fiber functor over each
  base object and a transition transformation over each base morphism, with
  the same two coherences). Each carries a category structure whose morphisms
  are the corresponding bundled transformations. `functorToDataIsoCat` is an
  isomorphism of categories with the functor category into the construction,
  both round trips holding by `rfl`; `functorFromDataEquivCat` is only an
  equivalence with the functor category out of it, because extracting the
  fiber functors restricts along `Grothendieck.ι` and so recovers them up to
  the canonical isomorphism `ιCompFunctorFromData` rather than on the nose.
  The contravariant data are the covariant data for `G ⋙ Cat.opFunctor` in the
  opposite category, with constructors and accessors phrased in morphisms of
  `C`; `Functor.leftOpEquiv` supplies the transport for the out-of direction.
  `Functor/Between.lean` substitutes the first description into the second:
  `FunctorCovToCovData` and its three variance counterparts carry a
  `FunctorToData` over each fiber and a `NatTransToData` over each morphism of
  the base, so the description is by data throughout rather than by functors
  and transformations into the codomain. Each carries a category whose
  morphisms likewise carry a `NatTransToData` over each fiber, is isomorphic
  to the corresponding category of `FunctorFromData` by comparisons that are
  mutually inverse on the nose (`functorCovToCovDataEquivFromData` and its
  counterparts, with identity unit and counit), and hence equivalent to the
  functor category (`functorCovToCovDataEquivCat`,
  `functorCovToContraDataEquivCat`, `functorContraToCovDataEquivCat`,
  `functorContraToContraDataEquivCat`).
- `Geb/Mathlib/CategoryTheory/DiscreteFibration/` — discrete
  fibrations of categories [LoregianRiehl2018]. `Basic.lean` carries
  the lifting data as a structure `DiscreteFibration p`: for each
  `g : b ⟶ p.obj c` a lift `hom g : src g ⟶ c`, unique among lifts.
  Uniqueness makes the structure a `Subsingleton`, so carrying it as
  data costs nothing and the fibre presheaf is definable without
  `Classical.choice`. It also relates the notion to mathlib's
  fibred-category API: `isHomLift_iff_arrow_mk_eq` identifies
  `Functor.IsHomLift` with equality of arrows, every morphism is
  cartesian (`isCartesian`), so a discrete fibration is a fibred
  category (`isFibered`), and the fibres are discrete categories
  (`fiber_eq_of_hom`, `fiber_hom_ext`). `Pullback.lean` gives the
  internal formulation, that the square of codomain maps
  `Arrow C → C`, `Arrow B → B` is a pullback of types
  (`IsDiscreteFibration`). `Elements.lean` defines
  `Functor.CoElements F` as the opposite of mathlib's
  `Functor.Elements`, presenting the category of elements of a
  presheaf over `B` rather than over `Bᵒᵖ`, with its projection `π F`
  and the lifting data on it. `FiberPresheaf.lean` defines the fibre
  presheaf `b ↦ p⁻¹(b)` and the functors `toElements`/`ofElements`
  between `C` and the category of elements of that presheaf, with the
  elementwise statements that they lie over `B` and are mutually
  inverse. `Packaged.lean` holds the forms that bundle this content
  into a mathlib construction — the converse
  `IsDiscreteFibration.toDiscreteFibration`, the equalities of
  composite functors, `elementsEquivalence` and `fiberPresheafIso` —
  and is the only module of the group in
  `GebMeta.classicalAllowedModules`, the other four staying within
  `propext` and `Quot.sound`.
- `Geb/Mathlib/Data/W/Basic.lean` — the two laws of the W-type fold
  mathlib does not state: the computation rule `WType.elim_mk` and
  uniqueness `WType.elim_unique`. Together with mathlib's `WType.elim`
  they are the initiality of `WType β` among algebras of the polynomial
  endofunctor `X ↦ Σ a, β a → X`, stated concretely. `WType.para`
  generalises the fold to a paramorphism, whose step additionally sees
  each node's children as subtrees, with computation rule `WType.para_mk`
  [Meertens1992]. `WType.beq` is Boolean equality of W-trees, decidable
  when the shape type has decidable equality and every direction type is
  finitely enumerable; `WType.beq_eq_true_iff` is its correctness lemma
  and `WType.instDecidableEq` the resulting `DecidableEq (WType β)`
  instance, which mathlib reaches only through `Encodable`, at the cost
  of an unwanted countability hypothesis. Depends on mathlib's
  `Data/W/Basic.lean` and `Geb/Mathlib/Data/FinEnum.lean`; no category
  theory.
- `Geb/Mathlib/Data/Tree/Ranked/Basic.lean` — ranked alphabets and their
  term algebras. `RankedAlphabet` carries a symbol count `card`, a common
  block width `width` with `width_pos`, the bound
  `card_le_two_pow_width` making the blocks lossless, and an arity per
  symbol; `Term` is the W-type of the finitary polynomial functor whose
  shape type is `Fin card` and whose direction family sends a symbol to
  `Fin` of its arity. `Term.mk` names the constructor at the alphabet's
  own arities, so a caller writes the arity once rather than meeting
  `Fin (arity ⟨v, h⟩)` where `Fin 0` was expected; `Term.size` counts
  nodes, `size_le_sum_ofFn` bounds a child's count by the sum over the
  children, and `Term.induction` gives induction in that presentation.
  `width_pos` is what supplies the descent's fuel through
  `t.size ≤ width * t.size`. `maxArity` is the largest arity of a symbol,
  zero at an alphabet with no symbols, and `arity_le_maxArity` bounds every
  symbol's arity by it. Depends on mathlib's `Mathlib/Data/W/Basic.lean`.
- `Geb/Mathlib/Data/Tree/Ranked/Code.lean` — the block spelling a
  symbol: `code` is the symbol's index in binary, least significant bit
  first, padded to the alphabet's width; `decodeBits` is the value a
  block denotes and `arOf` the arity of the symbol it denotes, absent
  where it denotes none. `length_code`, `decodeBits_code`,
  `arOf_decodeBits_code`, `testBit_decodeBits` and `getElem_code_eq` make
  the padding lossless and identify a block's entries both with its
  value's bits and with the symbol index's.
  `mod_two_mul` states the residue split the decoding needs, choice-free:
  mathlib's `Nat.mod_mul` says the same and depends on
  `Classical.choice`, and `omega` cannot discharge it because the modulus
  is a variable. `le_maxArity_of_arOf_eq_some` bounds an arity `arOf`
  yields by the alphabet's largest, since `arOf` returns only arities in
  `arity`'s image. Depends on `Geb.Mathlib.Data.Tree.Ranked.Basic` and
  mathlib's `Mathlib/Algebra/GroupWithZero/Nat.lean`.
- `Geb/Mathlib/Data/Tree/Ranked/Preorder.lean` — the preorder encoding
  of ranked terms and its inverse. `spell` emits a symbol's block
  followed by its children's spellings, in index order; `decodeBlock`,
  `parseChildren`, `parseStep`, `parseAux` and `parse` are the
  fuel-bounded recursive descent, and `encoding` packages the two as a
  `Computability.Encoding`, from which `spell_injective` follows.
  `Scan`, `scanStep`, `scanFrom` and `scanFinal` are the single
  right-to-left pass carrying an incomplete block, the count of pending
  subterms and a liveness flag; `validBool` and `Valid` are what it
  accepts, with a `DecidablePred` instance. `parse_spell` and
  `parse_eq_some_iff` give the retraction and its converse;
  `valid_spell` and `valid_iff_exists_spell` characterize the encoding's
  image as exactly the accepted words, and `valid_iff_isSome_parse` reads
  that characterization as a decision procedure.
  `length_buf_scanFinal_of_live` is what aligns block boundaries with the
  word's right end, and `add_one_mod` is the residue-of-a-successor
  identity it runs on, stated choice-free for the reason `mod_two_mul`
  is. `length_buf_scanFinal_lt` bounds the incomplete block strictly
  below the width at every state the scan reaches; `depth_scanFinal_le_length`
  bounds the pending count by the word's length; `valid_iff_scanFinal`
  restates validity as three conditions on the final state, in the manner
  of mathlib's `DyckWord`, whose fields `count_U_eq_count_D` and
  `count_D_le_count_U` play the roles the pending count and the liveness
  flag play here. `valid_iff_scanFinal`'s third condition, that the
  incomplete block is empty, is not implied by the other two at a general
  width, so stating validity as only the first two, as `DyckWord` does,
  would be false here. Depends on
  `Geb.Mathlib.Data.Tree.Ranked.Code` and mathlib's
  `Algebra/BigOperators/Ring/List.lean` and `Computability/Encoding.lean`.
- `Geb/Mathlib/Data/Tree/Ranked/Binary.lean` — the alphabet of one
  nullary and one binary symbol, one bit to a block, exhibiting the
  unlabelled binary trees as a term algebra. `binRanked` is the
  alphabet, `leafSym` and `nodeSym` its symbols, and `leaf` and `node`
  the two forms of its terms. At width one every block is a single bit,
  so the validity scan carries no incomplete block and its state
  reduces to a pending count and a liveness verdict: `depth` and `ok`
  read the two off a whole word, `buf_scanFinal_eq_nil` records that no
  incomplete block survives a step, `depth_le_length` bounds the
  pending count by the word length — the bound `Cobham.length_combSem_le`
  asks for — and `valid_iff_ok_and_depth_eq_one` restates
  validity as the two conditions on that counter form, the third
  holding of every word at width one. `ok_cons_false`, `ok_cons_true`,
  `depth_cons_false_of_ok` and `depth_cons_true_of_ok_of_two_le_depth`
  give the counter form one bit at a time. Depends on
  `Geb.Mathlib.Data.Tree.Ranked.Preorder` and mathlib's
  `Data/Fin/VecNotation.lean`.
- `Geb/Mathlib/Data/PFunctor/Univariate/` — the categorical reading of
  mathlib's univariate `PFunctor`. `Functor.lean` packages the
  interpretation as `PFunctor.functor : Type v ⥤ Type (max v uA uB)`,
  transported from the upstream `Functor` / `LawfulFunctor` instances
  along `ofTypeFunctor`. `W.lean` gives the W-type its algebra
  structure (`wAlgebra`), the algebra morphism into any algebra
  (`wElim`), initiality as `Unique` on the hom-sets (`wUniqueHom`), and
  the structure map as an isomorphism (`wStrIso`); all of it is
  `Classical.choice`-free. `Initial.lean` packages that initiality as
  mathlib's `Limits.IsInitial` (`wIsInitial`) and is listed in
  `GebMeta.classicalAllowedModules`, since
  `Limits.IsInitial.ofUnique` is `Classical.choice`-dependent.
  Consumers wanting a choice-free development use `wUniqueHom`
  directly. Depends on mathlib's `Data/PFunctor/Univariate/Basic.lean`,
  `CategoryTheory/Endofunctor/Algebra.lean`, and
  `Geb/Mathlib/Data/W/Basic.lean`, and mathlib's
  `CategoryTheory/Types/Basic.lean` and
  `CategoryTheory/Limits/Shapes/IsTerminal.lean`.
- `Geb/Mathlib/Data/PFunctor/Slice/` — slice polynomial functors on
  `Type`. Given a `PFunctor` with a direction-input map `r : Idx → dom`
  and a shape-output map `q : A → cod`, a restriction of the `PFunctor`
  interpretation defines a functor `Type/dom → Type/cod`.
  `Slice/Basic.lean` is the constructive core (`SliceDomPFunctor`,
  `SlicePFunctor`, `Compatible`, `obj`/`map` with functoriality),
  `Classical.choice`-free. `Slice/Functor.lean` packages it
  categorically: `domSubfunctor` cuts the `r`-compatible assignments out
  of the underlying polynomial functor `Over.forget dom ⋙ PFunctor.functor`,
  `domFunctor : Over dom ⥤ Type` reads that subfunctor as a functor, and
  `functor : Over dom ⥤ Over cod` is its `Functor.toOver` lift;
  that module is listed in `GebMeta.classicalAllowedModules` because
  mathlib's `Over` is `Classical.choice`-dependent at the type level.
  `Slice/W.lean` builds the W-type (initial algebra) of a slice
  endofunctor (`dom = cod = I`) on top of mathlib's `PFunctor` W-type.
  The root index `wIndexRoot` (a tree's root output index) is non-recursive; the
  domain-restriction predicate `WValid` comes from the non-dependent
  W-type eliminator `WType.elim`, which folds an index and a validity
  component together as `wIndexValid : P.W → WIndex I` (its index
  component agreeing with `wIndexRoot`). The carrier `W` is the
  admissible trees, with structure map `wIndex`, mutually-inverse
  constructor and destructor `W.mk`/`W.dest`, and eliminator `W.elim`
  into any slice algebra over `I`. Only the existence half of
  initiality is established (the carrier, its fixed-point structure,
  and the catamorphism `W.elim` with its laws), not uniqueness.
  `Classical.choice`-free. `Slice/FixedPoint.lean` names the structure the
  W-type and the M-type share: `SlicePFunctor.FixedPoint` is a type over
  `I` with mutually inverse constructor and destructor lying over `I`,
  and `SlicePFunctor.wFixedPoint` is the W-type as one.
  `Classical.choice`-free.
- `Geb/Mathlib/Data/PFunctor/Presheaf/` — presheaf polynomial functors
  (parametric-right-adjoint functors `(Iᵒᵖ ⥤ Type) ⥤ (Jᵒᵖ ⥤ Type)`),
  built as a restriction of `SlicePFunctor`. The per-layer structure
  mirrors the slice pattern: a `…Data` record bundles the operations, a
  `Prop`-valued `…Data.IsFunctorial` record carries the named law
  conditions, and the bundle wraps both. `Presheaf/Basic.lean` is the
  constructive core (`PresheafDomPFunctor`, `PresheafPFunctor`,
  `obj`/`map`, `objPresheaf` assembling the output as a
  presheaf), `Classical.choice`-free. `Presheaf/Functor.lean` packages
  the result as a categorical functor (`domFunctor`, `functor`); that
  module is listed in `GebMeta.classicalAllowedModules`.
  `Presheaf/Carrier.lean` builds, over a fixed point `S` of the underlying
  slice endofunctor and a `HereditaryNaturality` on it (a predicate
  satisfying the unfolding equation: it holds at a tree exactly when the
  root node is natural, `NodeNatural`, and it holds at every child), the
  root-only restriction `restrTree`, the carrier presheaf `carrier` of the
  hereditarily natural trees, and its mutually inverse constructor and
  destructor `carrier.mk`/`carrier.dest`, which commute with restriction
  and form the natural transformations `carrier.destNat`/`carrier.mkNat`;
  the presheaf W-type and the presheaf M-type are its instances.
  `Classical.choice`-free.
  `Presheaf/W.lean` builds the W-type (initial algebra) of a presheaf
  endofunctor (`I = J`) on top of the slice W-type, as the carrier
  presheaf of `SlicePFunctor.wFixedPoint`. Its carrier is the
  presheaf `W : Iᵒᵖ ⥤ Type (max uI uA uB)` whose fiber over `j` is the
  `ULift` of the hereditarily-natural slice W-trees indexed at `j`
  (`IsHereditarilyNatural`, the tree-level analogue of `IsNatural`, defined
  through the slice W-type's `Prop`-valued paramorphism); restriction is the
  root-only `wRestr`. The `ULift` places the fibers at the functor's value
  universe `max uI uA uB`, since the presheaf functor raises the value
  universe by `uI` through the total-space `Σ` of `elemProj`. Mutually
  inverse `W.mk`/`W.dest` exhibit `W` as a fixed point of the
  `objPresheaf`-action, and `W.elim` is the eliminator into any presheaf
  algebra, computed by a bespoke `WType.elim` fold whose value is guarded by
  hereditary naturality (the presheaf algebra acts only on natural nodes).
  Only the existence half of initiality is established (carrier, fixed
  point, and `W.elim` with `elim_mk`/`comp_elim`), not uniqueness.
  `MemW` states fiber membership on a raw W-tree, so that it can be
  decided by a fold, and `memW_iff_exists_obj` identifies it with the
  carrier's fiber. `Classical.choice`-free.
- `Geb/Mathlib/Data/PFunctor/Presheaf/WalkingArrow.lean` — families over
  ordinary W-types. `PresheafPFunctor.WalkingArrow.BaseIndependent`
  requires every direction of a base-level shape to lie at the base of
  the walking arrow `0 ⟶ 1`, represented by `Fin 2`. `basePFunctor`
  extracts the ordinary polynomial, `baseObjEquiv` identifies its action
  with the base component, and `baseWEquiv` identifies its mathlib W-type
  with the base of the presheaf W-type. `DependentW` is the family of
  fibres of restriction, indexed by that ordinary W-type; `index_mk`
  computes constructor indices and `totalEquiv` recovers the total space.
- `Geb/Mathlib/Data/FinEnum.lean` — choice-free `Decidable` instances
  for mathlib's `FinEnum`: `FinEnum.decidableForallFinEnum`
  (a bounded `∀`), `FinEnum.decidableForallSubtype` (a bounded `∀` over
  a decidable subtype, without forming a `FinEnum` on the subtype), and
  `FinEnum.decidablePiFinEnum` (`DecidableEq` of functions out of a
  finitely enumerable domain, given `DecidableEq` of the codomain).
  Each routes through `List.decidableBAll` over `FinEnum.toList`, unlike
  mathlib's own route through `Fintype`, which is `Classical.choice`-
  dependent. Also choice-free `scoped instance`s of `FinEnum` itself —
  `FinEnum.unit`, `FinEnum.finFin`, `FinEnum.finSum` — replacing
  mathlib's `FinEnum.punit`, `FinEnum.fin`, and `FinEnum.sum`,
  which route through `FinEnum.ofList` and are `Classical.choice`-
  dependent; resolved in preference to mathlib's under
  `open scoped FinEnum`. `Classical.choice`-free.
- `Geb/Mathlib/Data/PFunctor/Univariate/Finitary.lean` —
  `PFunctor.Finitary`, the condition that every shape has finitely many
  directions (`∀ a, FinEnum (P.B a)`). A reducible `abbrev` on
  `PFunctor` rather than a `class`, so `[F.Finitary]` is transparent to
  instance resolution and serves as the finitary binder for the slice
  and presheaf layers as well, through their `toPFunctor` projections.
  `Classical.choice`-free.
- `Geb/Mathlib/Data/PFunctor/Univariate/Obj.lean` — lemmas on the nodes
  `PFunctor.Obj` of a polynomial functor: `PFunctor.map_injective`,
  mapping along an injective function is injective; and
  `PFunctor.Obj.sndOfEq`, the child of a node at a direction of a shape
  proved equal to the node's shape, with `sndOfEq_congr` and
  `mk_sndOfEq`. `Classical.choice`-free.
- `Geb/Mathlib/Data/PFunctor/Slice/Decidable.lean` — decidability of
  the slice functor's term-level predicates, given `F.Finitary` and
  decidable equality of the base or output index type:
  `SliceDomPFunctor.decidableDirectionOver` and
  `SlicePFunctor.decidableShapeOver` decide the two fiber predicates;
  `SliceDomPFunctor.decidableForallDirection` decides a quantifier over
  the directions of a shape lying over an index;
  `SliceDomPFunctor.decidableCompatible` decides `Compatible`; and
  `SlicePFunctor.decidableWValid` decides `WValid`, computed by the
  `WType.elim` fold `wValidData`/`wValidStep` alongside the tree's root
  index in a single pass, with correctness lemma
  `wValidBool_eq_true_iff`. `Classical.choice`-free.
- `Geb/Mathlib/Computability/BellantoniCook/Basic.lean` — the function
  class `B` of [HeraudNowak2011] § 3.2: its arity relation as a
  `SlicePFunctor` over `ℕ × ℕ`, its syntax as that functor's slice
  W-type, and its semantics by the W-type's eliminator. `compChildren`
  orders a `comp` node's children as `Direction` gives them. Depends on
  `Geb.Mathlib.Data.PFunctor.Slice.W` and
  `Geb.Mathlib.Data.PFunctor.Univariate.Finitary`. `sigFinitary` resolves
  through `FinEnum.unit`, `FinEnum.finFin` and `FinEnum.finSum` under
  `open scoped FinEnum`. `evalRec` depends on `propext`; `sigFinitary`,
  `evalValue`, `evalStep` and `BC.eval` on `propext` and `Quot.sound`.
- `Geb/Mathlib/Computability/BellantoniCook/Tree.lean` — a recognizer
  for the preorder spellings of `binRanked`'s terms, as three
  expressions of `B`. `comb` is a `safeRec` carrying the stack depth and
  the underflow verdict in one value: the depth in unary offset by one
  while no node bit has been read below depth two, and the absorbing
  `[false]` once one has; `eqOne` tests a bitstring for length one;
  `isTree` applies `eqOne` to the scan's predecessor. `combSem_eq`
  identifies the scan with `RankedAlphabet.Binary.depth` and
  `RankedAlphabet.Binary.ok`; `eqOneSem_eq` identifies the one-test with
  a length test; `isTreeSem_eq_singleton_iff_valid` identifies the
  recognizer with `binRanked.Valid`, and
  `isTreeSem_eq_singleton_iff_exists_spell` composes that with
  `RankedAlphabet.valid_iff_exists_spell` to give acceptance of exactly
  the spellings of `binRanked`'s terms; `isTreeSem_eq_ite` restates the
  recognizer as the indicator of `binRanked.Valid`. The recognizer is a
  single scan rather than a recursive descent, a descent needing
  recursion on a safe argument, which the class forbids; each bit is
  read once. Depends on `Geb.Mathlib.Computability.BellantoniCook.Basic`,
  `Geb.Mathlib.Data.PFunctor.Slice.Decidable` and
  `Geb.Mathlib.Data.Tree.Ranked.Binary`.
- `Geb/Mathlib/Data/PFunctor/Presheaf/Decidable.lean` — decidability of
  the presheaf functor's naturality predicates.
  `PresheafDomPFunctorData.decidableIsNatural` decides `IsNatural`
  given finitarity, a finite index category (`FinEnum I` and finite
  hom-sets), and decidable equality of the input presheaf's values.
  `PresheafPFunctor.decidableIsHereditarilyNatural` decides
  `IsHereditarilyNatural` through a classless `Bool`-valued core,
  `isHereditarilyNaturalBoolCore` (a `WType.para` fold over the raw
  tree, with correctness lemma
  `isHereditarilyNaturalBoolCore_eq_true_iff`), taking every finiteness
  and decidability datum as an explicit argument because instance
  resolution does not traverse the `PresheafPFunctor` diamond to
  synthesise `decidableForallDirection` there. `Classical.choice`-free.
- `Geb/Mathlib/Data/PFunctor/Presheaf/Finite/Basic.lean` — finite
  presheaf polynomial functors: a bundled structure
  `FinitePresheafPFunctor` wrapping `PresheafPFunctor I J` with
  `FinEnum` evidence for shapes, directions, the domain index category
  and its hom-sets, and the codomain index category. Derived
  projections supply `DecidableEq` on the shape and index types.
  Forwarding instances supply the bundled evidence to the existing
  general-tier decision procedures (`decidableIsNatural`,
  `decidableCompatible`, `decidableShapeOver`,
  `decidableDirectionOver`). `Classical.choice`-free.
- `Geb/Mathlib/Data/PFunctor/Presheaf/Finite/W.lean` — decidable
  membership in the carrier presheaf's fiber for finite presheaf
  polynomial endofunctors. The `Bool`-valued validator `wValidBool`
  conjoins slice admissibility (`SlicePFunctor.wValidBool`) and
  hereditary naturality (`isHereditarilyNaturalBoolCore`), and
  `memWBool` adds the index test; `wValidBool_eq_true_iff` and
  `memWBool_eq_true_iff` are their correctness lemmas, the latter
  stated against `PresheafPFunctor.MemW`, so `decidableMemW` decides
  the whole fiber condition by combining the admissibility and naturality
  folds with the root-index test. Forwarding instances for
  `decidableWValid` and `decidableIsHereditarilyNatural`;
  `decidableEqW` provides `DecidableEq` on raw W-trees.
- `Geb/Mathlib/Data/PFunctor/Presheaf/Arrow.lean` — types dependent
  on a W-type, as a presheaf polynomial endofunctor on the walking
  arrow (mathlib's preorder category on `Fin 2`, whose presheaves are
  type families). `PFunctor.dependent P fam` is the endofunctor
  assembled from a base `PFunctor` `P` and a family `fam` giving each
  shape `a` of `P` a `SliceDomPFunctor` over `P.B a`; its value at `0`
  reads only the input's value at `0`, so its W-type's fiber over `0`
  is `P.W` (`baseEquiv`, through the folds `toBase` and `ofBase`) and
  its fiber over `1` is a type family over `P.W`. `Fiber t` is that
  family, the fiber of the W-type's restriction map along the arrow
  (`fiber_iff` restates the condition through `toBase`), and
  `fiberEquiv` / `fiberMkEquiv` are its computation rule: the fiber over
  `WType.mk a f` is the value of `fam a` on the family of fibers over
  the children `f`. `isHereditarilyNatural_mk_iff_arrow` reduces
  hereditary naturality on the walking arrow to its one non-identity
  morphism. `Classical.choice`-free.
  `Classical.choice`-free.
- `Geb/Cslib/Foundations/Data/PFunctor/Free.lean` — executable code for
  `PFunctor.FreeM.rec`, the recursor of Cslib's free monad of a polynomial
  functor, supplied by `compile_inductive%`, so that a definition recursing
  through it is computable; a fold through `PFunctor.FreeM.liftM` is
  computable without it but cannot return a value whose type depends on
  the term. Issuing the command again where it is in scope fails, so a
  module needing the compiled recursor imports this one. The mirror
  `GebTests/Cslib/Foundations/Data/PFunctor/Free.lean` evaluates the
  variable at a leaf of a term, a function of that dependent kind.
- `Geb/Prototypes/BitStream.lean` — specialization of mathlib's M-type
  construction to the bitstring polynomial `1 + Bool × X`.
  Its W-type is `List Bool`; bounded approximations are lists of
  bounded length, agreement is equality after truncation, and the
  M-type is equivalent to `Stream'.Seq Bool`. The equivalences
  preserve constructors, finite observations, corecursion, and the
  embedding of finite bitstrings.
- `Geb/Prototypes/MType.lean` — the M-type of an arbitrary polynomial
  functor `Q`, constructed from W-types. `MType/Depth.lean` is the W-type
  of depths,
  stated at every pair of universes, with dependent elimination
  `Depth.rec` computed by the fold. `MType/Approx.lean` defines the
  observations `Approx Q n` as the fibres of the walking-arrow presheaf
  W-type of `PFunctor.dependent` over the depths, with computation rules
  `zeroEquiv` and `succEquiv` (`Approx Q (succ n) ≃ Q.Obj (Approx Q n)`),
  truncation, agreement and the finite unfoldings of a coalgebra.
  `MType/Basic.lean` defines the carrier `M Q`, the agreeing root trees of
  the slice W-type `bundleSig`, whose root has one child per depth; the
  constructor `M.mk`, the destructor `M.dest`, which reads the root shape
  from the observation of depth one and each child from the children of
  the positive-depth observations, and the corecursor `M.corec`;
  `M.dest_mk` and `M.mk_dest`; terminality among coalgebras,
  `M.dest_corec` with `M.corec_unique`; and the bisimulation principle
  `M.bisim`. `MType/Equiv.lean` identifies the observations with
  mathlib's approximations and `mEquiv : M Q ≃ Q.M`, preserving
  observations, the constructor (`mEquiv_mk`) and the corecursor
  (`mEquiv_corec`). `MType/Hereditary.lean` defines the predicates holding
  hereditarily along a coalgebra, the coinductive counterpart of the
  inductive predicates with step `P x ∧ ∀ b, ih b`: `Hereditary c P` is
  the conjunction over the depths of the iterates `HereditaryAt c P n`,
  defined by `Depth.rec`; `hereditary_iff` makes it a fixed point and
  `hereditary_coinduct` the greatest one. `MType/Slice.lean` defines the
  M-type `SliceM F` of a slice endofunctor `F : SlicePFunctor I I` as the
  trees of `M F.toPFunctor` hereditarily satisfying `NodeAdmissible` (the
  children's root indices lie over the direction-input map), indexed by
  `SliceM.index`, the output index of the root shape; `SliceM.mk` and
  `SliceM.dest` are mutually inverse, and `SliceM.corec` from a slice
  coalgebra lies over `I` (`comp_corec`), is a morphism of slice
  coalgebras (`dest_corec`) and is unique (`corec_unique`).
  `MType/Presheaf.lean` defines the carrier presheaf `PresheafM F` of a
  presheaf endofunctor `F : PresheafPFunctor I I` as the carrier presheaf
  of `Presheaf/Carrier.lean` at `SliceM.fixedPoint`, the slice M-type as a
  fixed point, with its fibre over `j` the trees indexed at `j` that are
  hereditarily natural (`PresheafM.IsHereditarilyNatural`, the coinductive
  form of `NodeNatural`); the generic `carrier.destNat` makes it a
  coalgebra of `objPresheaf`;
  `PresheafM.corec` into it from a presheaf coalgebra valued in
  `Type (max uI uA uB)` is natural by the one-level `sliceCorec_map`, is a
  morphism of coalgebras (`dest_corec`) and is unique (`corec_unique`).
  `Classical.choice`-free. Depends on
  `Geb/Mathlib/Data/PFunctor/Presheaf/Arrow.lean` and mathlib's
  `Data/PFunctor/Univariate/M.lean`.
- `Geb/Prototypes/BitStream/WConstruction.lean` — the M-type of
  `Geb/Prototypes/MType.lean` at the bitstring polynomial, `Stream`, with
  its successor computation rule, finite unfoldings, corecursor,
  constructor, destructor and tail in the layer form
  `Option (Bool × X)`, and comparisons with the bounded prefixes, the
  observations and `Stream'.Seq Bool` preserving the corecursor and the
  embedding of finite bitstrings.
- `Geb/Prototypes/BitStream/Oitavem.lean` — bitstreams coded by
  expressions of Oitavem's Logs, with a logspace recognizer of the codes.
  `Oitavem/Sig.lean` is the finitary bundle signature: the root, with one
  child in place of the one child per depth of `Geb.MType.bundleSig`,
  and the shapes of Logs, over the arities with a root index; each shape
  is coded uniformly as a set bit, five tag bits and eight numerals, the
  arities a node produces and requires of its children, its number of
  children and one parameter, and a table of atomic constraints per
  constructor determines the numerals and drives the decoder.
  `Oitavem/Bundle.lean` embeds trees of Logs and proves `bundleEquiv`: the
  admissible trees at the root index are the expressions of one normal
  and no safe argument. `Oitavem/Stream.lean` defines `toStream`, the
  stream an expression codes by corecursion on its values at the depths,
  with `get?_seq_toStream`. `Oitavem/Fields.lean`, `Oitavem/Label.lean`
  and `Oitavem/Edge.lean` write the numeral pointers, the constraints and
  the signature's label and edge checks as expressions of the logspace
  subalgebra, `LabelExpr.computesLabel` and `EdgeExpr.computesEdge` their
  correctness; the redundant numerals make the edge check independent of
  either shape's constructor. `Oitavem/Recognize.lean` composes the
  recognizer with the test of the root's fixed prefix,
  `recognize_iff_spellExpr` its specification, `recognizerSem_eq` the
  expression's agreement with it and `decodeStream_spellExpr` the stream
  a code denotes; `Oitavem/Tail.lean` codes the tail of a stream by the
  composite of the expression with the successor, `dest_toStream` the
  generator law the coded stream satisfies and `tailWord_spellExpr` the
  tail on words as a constant rewrite of the code; `Oitavem/Head.lean`
  evaluates the head of a coded stream, `headCode_eq_decodeStream` its
  agreement with the decoded stream, `toStream_eq_corec` the coded stream
  as the corecursion of the coalgebra the head and tail form on codes, and
  `length_valueAt_le` the length of a value at a depth as a double
  exponential in the code's size; `Oitavem/Tree.lean` reads an expression
  as an element of the M-type of any coded signature, `toM` the
  corecursion whose state is a path word, the shape at a node the decoding
  of the value at its word or the signature's default shape, and
  `iselect_toM` the shape at a path as the shape read at the path's word;
  `Sig.lean`'s
  `codedPlain` is the signature of Logs as a coded signature, the same
  codes without the root, and `Oitavem/Plain.lean` its recognizer as an
  expression, `recognizerPlainSem_eq_singleton_iff` its acceptance of
  exactly the spellings of expressions of Logs at every arity;
  `Oitavem/Machine.lean` reads the machine bounds of both recognizers off
  the subalgebra's soundness theorem, and `Oitavem/Tree.lean`'s path
  theorems inherit the dependence of mathlib's `PFunctor.M.dest` (both
  listed in `GebMeta.classicalAllowedModules`). The other modules are
  `Classical.choice`-free. Depends on
  `Geb.Prototypes.Computability.Oitavem.Syntax`,
  `Geb.Prototypes.Computability.Oitavem.Size`,
  `Geb.Prototypes.BitStream.WConstruction` and
  `Geb.Prototypes.Computability.SizeBounded.Logspace.WTree`.
- `Geb/Mathlib/CategoryTheory/FreeCoprodCompDisc.lean` — the free
  coproduct completion of a type `D` treated as a discrete category:
  the category of families of elements of `D` (the discrete case of
  the family construction `Fam C`, a Grothendieck construction).
  Objects pair an index type with a `D`-valued assignment; morphisms
  (`Hom`, with the codomain transport `homOfEq`) are index functions
  commuting with the assignments. `Map`/`MapMor` are the object-map
  and morphism-map components of functors between the free coproduct
  completions of two (generally different) types, with `Endo`/`EndoMor`
  the endofunctor specializations `Map D D`/`MapMor D D`, and
  `coprod`/`coprodMor` are the indexed coproducts with their
  functorial action, `Hom.comp` their composition (in diagrammatic
  order) and `Hom.id` their identity, with the category laws
  (`Hom.id_comp`/`Hom.comp_id`/`Hom.comp_assoc`) and the
  functoriality of `coprodMor`
  (`coprodMor_id`/`coprodMor_comp`). `coprodPair`/`plus` are the
  binary coproduct and its
  fixed-left-object specialization, with injections
  `coprodPairInl`/`coprodPairInr` (whose two summands may sit at
  different index universes) and the universal cotuple
  `coprodPairDesc`; `copower`/`copowerEquiv` are the copower and its
  universal property; `lift`/`homLiftEquiv` are the `ULift` renaming
  of an object and its universal property. `Iso` is the isomorphism
  type (a name-type equivalence commuting with the decodings), with
  `refl`/`symm`/`trans`, the transport `isoOfEq`, and the congruence
  `coprodIso` of `coprod` along an index equivalence and a family of
  isomorphisms of the summands. `emptyObj`/`emptyDesc` are the
  initial object and its universal morphism, with uniqueness.
  `coprodInj`/`coprodDesc`/`coprodHomEquiv` are the injections, the
  cotuple, and the universal property of the indexed coproduct, with
  the composition compatibilities; `coprodPairMor` is the functorial
  action of `coprodPair` on morphisms, with its laws.
  `homSingletonEquiv` describes morphisms out of a singleton object
  as the fiber of the decoding over its value. `Iso.hom`/`Iso.invHom`
  are the underlying morphisms of an isomorphism, with the inverse
  laws. No mathlib
  `Category` instance is taken: the categorical packaging is deferred
  to a `Classical.choice`-enabled wrapper (see `TODO.md` § Complete
  Theorem 2.4 for `IndRec`). `Classical.choice`-free.
- `Geb/Mathlib/CategoryTheory/FreeCoprodCompDisc/NatTrans.lean` —
  natural transformations between morphism-mapped object maps of
  free coproduct completions: the naturality condition
  (`IsNatTrans`), the transformation space (`NatTrans`, a subtype
  over the `Prop`-valued condition), the vertical structure
  (`NatTrans.id`/`NatTrans.vcomp` with the category laws),
  whiskering and horizontal composition with the coherence and
  interchange laws (taking the outer morphism map's
  `PreservesId`/`PreservesComp` laws as hypotheses), inverse pairs
  (`NatTrans.IsInverse`) with the conversion of a natural family
  of isomorphisms (`NatTrans.ofIsoFamily`/`invOfIsoFamily`),
  transport equivalences
  (`NatTrans.equivOfInverseTarget`/`equivOfInverseSource`,
  `NatTrans.congrSource`), the coproduct decomposition
  (`natCoprodEquiv`), and the copower–Yoneda adjunction
  (`natCopowerPlusEquiv`). `Classical.choice`-free.
- `Geb/Mathlib/Data/PFunctor/IndRec/` — codes for positive
  inductive-recursive definitions (Dybjer–Setzer IR codes, following
  Ghani–Nordvall Forsberg–Malatesta Section 2; the module docstring
  carries the citations). `IR I O` is the type of codes with input
  index type `I` and output index type `O` (the input/output split
  follows Hancock–McBride–Ghani–Malatesta–Altenkirch Definition 3):
  the W-type of the polynomial functor `IR.pFunctor` whose shapes are
  the three code constructors (`IR.iota`, `IR.sigma`, `IR.delta`)
  and whose directions are their subcode arities. One functor layer
  carries a destructor interface (`IR.Dest` and the dependent
  `IR.DepDest`, each with `elim`/`elimInv` and the equivalences
  `IR.destEquiv`/`IR.depDestEquiv`); the code type carries
  extensionality (`IR.ext`/`IR.snd_eq_of_eq`), the eliminator
  `IR.elim`, the induction principle `IR.induction`, and the dependent
  recursor `IR.rec`, derived through the fold into a sigma type
  (`IR.sigmaRec`) with step arguments
  `IR.RecStep`/`IR.InductionStep` specializing the `Sort`-valued
  `IR.Step`. A code is interpreted as a functor from the free
  coproduct completion of `I` to that of `O`
  (both treated as discrete categories,
  `CategoryTheory.FreeCoprodCompDisc`, its own module above):
  `IR.interpObj` and `IR.interpMor` are the object and morphism maps
  of the interpretation, with the propositional computation rule
  `IR.rec_mk` and the functor laws (see the
  `Geb/Mathlib/Data/PFunctor/IndRec/Functor.lean` entry below). The
  initial algebras of the interpreted endofunctors (the `IR I I`
  case) are constructed in
  `Geb/Mathlib/Data/PFunctor/IndRec/W.lean`, below; their
  uniqueness is deferred (see `TODO.md` § Complete Theorem 2.4 for
  `IndRec`). `IR.precomp` precomposes a code along a coproduct (the `γ^i` of
  Hancock–McBride–Ghani–Malatesta–Altenkirch, Definition 3's
  discussion and Lemma 4, which asserts existence only; this
  construction is the project's), with computation rules at each
  code constructor (Hancock–McBride–Ghani–Malatesta–Altenkirch,
  Lemma 4). `IR.interpPrecompIso` establishes Lemma 4:
  interpreting a precomposed code is isomorphic to interpreting the
  original code at the coproduct object, generated by `IR.rec` from
  per-shape steps; the paper states an equality, recorded here as the
  deviation to a pointwise isomorphism (the naturality upgrade is
  `IR.interpPrecompIso_natural` in `Naturality.lean`, below).
  `IR.interpDeltaIso` establishes Lemma 3: the dependent product
  (`delta`) interpretation is isomorphic to the indexed coproduct,
  over its direction assignments, of copowers of the subcode
  interpretations by the morphisms into the object; the paper states
  a natural isomorphism, recorded here as the deviation to the
  pointwise statement (the per-summand natural form is
  `IR.natDeltaEquiv` in `Naturality.lean`, below).
  `Classical.choice`-free.
- `Geb/Mathlib/Data/PFunctor/IndRec/Hom.lean` — the homset of `IR`
  codes (Hancock–McBride–Ghani–Malatesta–Altenkirch Definition 8),
  `IR.Hom`, by `IR.elimAlg` on the domain code with `IR.InnerHom`
  (`IR.elimAlg` on the codomain) in the `ι`-case. The identity morphism
  `IR.id` — a construction, since the paper gives no explicit one — is
  built through a list-generalized pre-unit `IR.preUnitStack`, using
  injection helpers (`IR.sigmaPush`, `IR.deltaEmptyPush`,
  `IR.msigmaPush`) and a navigation construction (`IR.deltaNavBase`,
  `IR.deltaNav`) up an iterated-precomposition tower recorded by
  `IR.mprecomp` (folding `IR.precomp` over a list of superscript
  objects `IR.SupObj`). The recursions of `IR.sigmaPush`,
  `IR.deltaEmptyPush`, and `IR.preUnitStack` run over named motives
  and steps, so each carries its computation equations at the three
  code constructors (`IR.sigmaPush_mk_iota` and its siblings).
  `Classical.choice`-free.
- `Geb/Mathlib/Data/PFunctor/IndRec/Functor.lean` — the
  functoriality content of Theorem 2.4 of
  Ghani–Nordvall Forsberg–Malatesta (attributed there to
  Dybjer–Setzer): the characterizing equations of `IR.interpMor`
  at each code constructor (from the propositional computation
  rule `IR.rec_mk` of `Basic.lean`), and preservation of identity
  (`IR.interpMor_id`) and composition (`IR.interpMor_comp`), so
  the interpretation of a code is a functor between free coproduct
  completions. The composition proof eliminates the
  morphism-commutation equalities before the shape split, reducing
  both laws to the functoriality of `FreeCoprodCompDisc.coprodMor`
  (`coprodMor_id`/`coprodMor_comp`, with the identity `Hom.id` and
  category laws, in `FreeCoprodCompDisc.lean`).
  `Classical.choice`-free.
- `Geb/Mathlib/Data/PFunctor/IndRec/Naturality.lean` — Theorem 3
  of Hancock–McBride–Ghani–Malatesta–Altenkirch: the homset
  between two codes is equivalent to the space of natural
  transformations between their interpretations
  (`IR.interpHomEquiv`, with the directions
  `IR.interpHom`/`IR.natToHom` and their round-trip laws), by
  `IR.rec` on the domain code. The `δ`-case goes through the
  per-summand naturality upgrade of Lemma 3 (`IR.deltaInto`,
  `IR.deltaDesc`, `IR.natDeltaEquiv`), the copower–Yoneda
  adjunction, the plus-lift bridge (`IR.plusLiftBridgeNat`), and
  the naturality upgrade of Lemma 4
  (`IR.interpPrecompIso_natural`); the `σ`-case through the
  coproduct decomposition; the `ι`-case through the ∅-evaluation
  equivalence (`IR.natIotaEquiv`) and the `InnerHom` fiber
  equivalence (`IR.innerHomEquiv`). `Classical.choice`-free.
- `Geb/Mathlib/Data/PFunctor/IndRec/Category.lean` — Corollary 2
  of Hancock–McBride–Ghani–Malatesta–Altenkirch: `IR` codes over a
  fixed input/output index pair, with the homsets of Definition 8,
  form a category. Composition (`IR.comp`) is the code morphism
  carried by the vertical composite of the interpreted
  transformations, and the category laws (`IR.id_comp`,
  `IR.comp_id`, `IR.comp_assoc`) follow from the vertical laws
  together with the round-trip laws of the Theorem 3 equivalence;
  `IR.interpHom_comp` records that the interpretation is
  functorial on composition; `IR.interpHom_id` records that it is
  functorial on the identity and, consumed by the identity laws as
  the identity-image equation, is proved by induction on the domain
  code with the stack of `IR.preUnitStack` generalized
  (`IR.interpHom_preUnitStack`), against the semantic counterpart of
  that stack: the iterated coproduct tower (`IR.mplus`,
  `IR.mplusInj`, `IR.mplusMorMap`) with its iterated Lemma 4
  isomorphism (`IR.mprecompIso`, natural in the interpreted object
  by `IR.mprecompIso_natural`) and the semantic pre-unit component
  (`IR.preUnitComponent`). The induction consumes the
  characterizing equations of `IR.interpHom` at each code
  constructor (`IR.interpHom_iota`, `IR.interpHom_sigma`,
  `IR.interpHom_delta`) and a characterization of each injection
  helper of `Hom.lean` as composition with an explicit semantic
  inclusion (`IR.interpHom_sigmaPush`,
  `IR.interpHom_deltaEmptyPush`, `IR.interpHom_msigmaPush`,
  `IR.interpHom_deltaNavBase`, `IR.interpHom_deltaNav`).
  `Classical.choice`-free.
- `Geb/Mathlib/Data/PFunctor/IndRec/Universes.lean` — `univCode`
  instantiates the theory: the code of the universe generated by an
  arbitrary family of starting types and closed under dependent sums
  and dependent products (Ghani–Nordvall Forsberg–Malatesta
  Examples 2.5 and 2.6, combined and generalized), assembled from
  constructor subcodes (`univBinder`, `univSigma`, `univPi`,
  `univIota`, `univConstructorCode` over the constructor index
  `UnivConstructor`), with interpretation maps
  `univEndo`/`univEndoMor`. `Classical.choice`-free.
- `Geb/Mathlib/Data/PFunctor/IndRec/Container.lean` — `contCode`
  translates a simple container (a `PFunctor`) to an `IR` code over
  the unit type (Hancock–McBride–Ghani–Malatesta–Altenkirch
  Example 1). `Classical.choice`-free.
- `Geb/Mathlib/Data/PFunctor/IndRec/Slice.lean` — the two
  code-level translations between `IR` codes and slice polynomial
  functors (Hancock–McBride–Ghani–Malatesta–Altenkirch Lemmas 1 and
  2 / Definition 5): `IR.sliceCode` from a `SlicePFunctor` to a
  code, and `IR.toSlicePFunctor` from a code to a `SlicePFunctor`,
  the latter by `IR.elimAlg` from per-constructor components
  (`IR.toSlicePFunctorIota`, `IR.toSlicePFunctorSigma`,
  `IR.toSlicePFunctorDelta`) with its computation rules.
  `Classical.choice`-free.
- `Geb/Mathlib/Data/PFunctor/IndRec/W.lean` — the data type and
  decoder an endo-code describes
  (Hancock–McBride–Ghani–Malatesta–Altenkirch Section 3's `µ γ`,
  `decode γ` and `in`): `IR.W` is the W-type
  (`Geb/Mathlib/Data/PFunctor/Slice/W.lean`) of the code's slice
  polynomial functor, `IR.wDecode` that W-type's structure map, and
  `IR.W.mk` the algebra structure map, with algebra law
  `IR.wDecode_mk`. Routing through the translation is what makes
  the fixed point available: a data type defined directly as the
  fixed point of `IR.interpObj γ` would be rejected for a code
  variable `γ`. `IR.W.mk` needs a node of the direct interpretation
  presented as a node of the translated polynomial — one direction
  of Lemma 2 — and that presentation is folded together with the
  interpretation and the functor into `IR.PosSlice`, computed by
  `IR.posSlice`. The fold is by the eliminator `IR.elim` and not the
  recursor `IR.rec`, so it computes definitionally and the tower
  above it reduces on closed codes; `IR.posSlice_interp` and
  `IR.posSlice_spf` identify its first two components with
  `IR.interpObj` and `IR.toSlicePFunctor`. Stated for codes whose
  index universe does not exceed their arity universes.
  `Classical.choice`-free.
- `Geb/Mathlib/Data/PFunctor/IndRec/Indexed.lean` — codes for small
  indexed induction-recursion
  (Hancock–McBride–Ghani–Malatesta–Altenkirch Section 6). `IIR I D
  J E` describes a family of inductive-recursive definitions,
  indexed by `I` on the way in and `J` on the way out with `D` and
  `E` the decoding type at each index; it is the W-type of
  `IIR.pFunctor`, with constructors `IIR.iota` (naming the output
  index it lands at as well as the value it decodes to),
  `IIR.sigma`, `IIR.delta` (carrying an index assignment choosing
  each recursive field's input index) and the single-field
  `IIR.delta1`. `IIR.interp` is the direct interpretation as a
  functor between families of slices (`IIR.FamSlice`), and
  `IIR.toIR` the reduction to an `IR` code over the total spaces,
  which turns the index assignment into a dependent sum over the
  pointwise condition that the recursive fields landed where it
  demands. `IIR.W` and `IIR.wDecode` derive the indexed family of
  data types and their decoders from `IR.W` and `IR.wDecode` of the
  reduced code, by cutting into fibres over the index.
  `Classical.choice`-free.
- `Geb/Mathlib/Data/PFunctor/IndRec/Language.lean` — the language
  of sums and products (Hancock–McBride–Ghani–Malatesta–Altenkirch
  Example 2): numerical expressions closed under constants, finite
  sums and finite products, each decoding to its value. The code
  `Language.code` is an endo-code over `ℕ`; `Language.Expr` and
  `Language.value` are the expressions and their values, and
  `Language.lit`, `Language.sum` and `Language.prod` the
  constructors — the summand family of `Language.sum` indexed by
  `Fin` of the *value* of the bound, which is what makes the
  definition inductive-recursive. `Language.value_sumFirstFive`
  checks the paper's example expression against the value it
  states. `Classical.choice`-free.
- `Geb/Mathlib/Data/PFunctor/IndRec/BoveCapretta.lean` — the
  Bove–Capretta domain of a call-by-value evaluator
  (Hancock–McBride–Ghani–Malatesta–Altenkirch Example 3, applying
  Bove–Capretta). `BoveCapretta.Tm` is the untyped lambda terms in
  de Bruijn form, as the W-type of a polynomial functor, with
  `BoveCapretta.tmShift`, `BoveCapretta.tmSubst` and
  `BoveCapretta.subst0` its substitution operations, all computed
  by `WType.elim`. `BoveCapretta.code` is the `IIR` code of the
  evaluator's domain, whose application case chooses how to carry
  on from the value the first recursive field delivers and takes
  its third field at an index built from the second's — the use of
  the delivered values that an inductive family without the
  simultaneous decoding could not express. `BoveCapretta.Dom` and
  `BoveCapretta.eval` are the domain predicate and the evaluator
  reading a value off a domain element, and
  `BoveCapretta.eval_identityApp` evaluates the self-application of
  the identity. `Classical.choice`-free.
- `Geb/Mathlib/Data/Vector/OfFn.lean` — a choice-free `ofFn` for
  root `Vector`. Core's `Vector.ofFn` indexing lemmas depend on
  `Classical.choice` through the private `Array.getElem_ofFn_go`;
  `Vector.ofFnC` routes construction through `List.ofFn` instead,
  leaving the result array-backed and indexing constant-time.
  `Vector.get_eq_getElem` bridges to the `getElem` API.
  `Classical.choice`-free.
- `Geb/Mathlib/Data/Vector/Scatter.lean` — `Vector.scatter` writes a
  list of index-value pairs into a vector in one left-to-right pass,
  with `get_scatter_of_not_mem` for an index no pair carries and
  `get_scatter_of_mem` for an index carried with a single value. The
  second hypothesis is uniqueness of the value rather than
  distinctness of the indices, so a list of constant value needs no
  `Nodup`. Both lemmas quantify over the starting vector, and so
  apply part-way through a pass. `Classical.choice`-free.
- `Geb/Mathlib/Data/List/NodupEquivFin.lean` — extensions of
  mathlib's `Mathlib/Data/List/NodupEquivFin.lean`.
  `List.Nodup.getEquivC` rebuilds `List.Nodup.getEquiv` choice-free,
  substituting `List.idxOf_lt_length_of_mem` for the
  `Classical.choice`-dependent `List.idxOf_lt_length_iff`.
  `Fin.compressEquiv` renumbers the indices of `Fin n` satisfying a
  `Bool`-valued predicate onto an initial segment; it is in the `Fin`
  namespace, the module's `List` content being the rebuild.
  `Classical.choice`-free.
- `Geb/Mathlib/Data/Vector/NodupEquivFin.lean` —
  `Vector.invOfInjective` inverts an injective vector, stated over
  the `get` view rather than over `toList.Nodup`, with
  `invOfInjective_apply` reading its forward direction back as the
  vector's lookup. `Classical.choice`-free.
- `Geb/Mathlib/Data/UnionFind/OfEdges.lean` —
  `Batteries.UnionFind.Sized`, a union-find of a fixed size, so that
  its indices are `Fin n` and no operation changes their type;
  `Sized.ofEdges` folds `union` over a list of pairs. The two
  theorems about it are the two directions of correctness: every
  listed pair is merged, and nothing beyond them is, the latter in
  eliminator form rather than as a characterisation of the merged
  relation as an equivalence closure. Its upstream target is
  Batteries rather than mathlib4, per `TODO.md` § Upstream
  destination of core- and Batteries-targeted content.
  `Classical.choice`-free.
- `Geb/Mathlib/CategoryTheory/FinSetSkel/Basic.lean` — `FinSetSkel`,
  a skeletal category of finite sets whose morphisms are
  length-indexed vectors of codomain indices. Objects are a one-field
  structure, so the length projection reduces at reducible
  transparency; morphisms carry `DecidableEq` and `Repr`, both pinned
  to choice-free terms, and the representation is sealed once the
  `ofVec`/`toVec` API is in place. `Classical.choice`-free.
- `Geb/Mathlib/CategoryTheory/FinSetSkel/Skeleton.lean` — the
  comparison with `FintypeCat.Skeleton`. The comparison functors are
  mutually inverse on the nose, giving an isomorphism in `Cat` and
  not merely an equivalence, together with the transported `Skeletal`
  and `IsSkeletonOf`. Allowlisted for `Classical.choice`:
  `CategoryTheory.Cat.category` depends on it, so an `Iso` in `Cat`
  carries the dependence however it is built.
- `Geb/Mathlib/CategoryTheory/FinSetSkel/Quotient.lean` — the
  coequalizer of a parallel pair in `FinSetSkel`, computed: the pairs
  a parallel pair generates are folded through
  `Batteries.UnionFind.Sized.ofEdges`, the roots are renumbered onto
  an initial segment by `Fin.compressEquiv`, and the carrier's length
  is the number of roots. The carrier, projection and factorisation
  are stated over the application-normal form `f.toVec.get i`, and
  each of the three definitions calling `Vector.ofFnC` carries an
  unfolding lemma stated by hand, `rw [Vector.get_ofFnC]` reporting no
  occurrence of the pattern where the index types differ.
  `Classical.choice`-free.
- `Geb/Mathlib/CategoryTheory/FinSetSkel/Coequalizer.lean` — the
  packaging of that construction as `ColimitCocone (parallelPair f g)`,
  the per-diagram `HasColimit`, and `HasCoequalizers FinSetSkel`.
  Allowlisted for `Classical.choice`: `Cofork.ofπ`,
  `Cofork.IsColimit.mk` and
  `hasCoequalizers_of_hasColimit_parallelPair` each depend on it,
  while the construction being packaged does not.
- `Geb/Mathlib/CategoryTheory/ElementaryTopos.lean` — the
  `ElementaryTopos` class: a cartesian closed category with a
  subobject classifier, carrying chosen data for the generators of
  its finite limits and finite colimits — the cartesian and closed
  structures, the initial object, binary coproducts, equalizers,
  coequalizers, and the classifier — and deriving `HasInitial`,
  `HasBinaryCoproducts`, `HasEqualizers`, `HasCoequalizers`,
  `HasFiniteCoproducts`, `HasFiniteLimits` and `HasFiniteColimits`
  from them. Accessors are definitions for the data-carrying classes
  and instances for the `Prop` classes. `tensorUnitIsoΩ₀` compares
  the cartesian terminal with the classifier's `Ω₀`, both being
  terminal. The source and test modules are listed in
  `GebMeta.classicalAllowedModules`, the module being a wrapper over
  mathlib's `Classical`-dependent category theory.
- `Geb/Mathlib/Data/Fin/Basic.lean` — choice-free division,
  remainder and pairing on `Fin`. Batteries' `Fin.divNat` proves its
  bound through `Nat.div_lt_of_lt_mul`, which depends on
  `Classical.choice`; `Fin.divNatC`, `Fin.modNatC` and `Fin.pairC`
  are choice-free counterparts of `Fin.divNat`, `Fin.modNat` and
  `Fin.mkDivMod`, with the round trips `Fin.divNatC_pairC`,
  `Fin.modNatC_pairC` and `Fin.pairC_divNatC_modNatC` exhibiting them
  as a bijection `Fin m × Fin n ≃ Fin (m * n)`. `Fin.modNat` and
  `Fin.mkDivMod` depend on no axiom outside `propext`, so
  `Fin.modNatC` and `Fin.pairC` are present for uniformity rather
  than necessity: both round trips stated over `Fin.divNat` inherit
  its dependence on `Classical.choice`. `Nat`'s division and order
  API interleaves choice-dependent lemmas with choice-free ones under
  no separating convention, so the bound proofs route through `omega`
  over individually named hypotheses or through case analysis on
  `Nat.lt_or_ge`. The upstream target is Batteries rather than
  mathlib4, per `TODO.md` § Upstream destination of core- and
  Batteries-targeted content. `Classical.choice`-free.
- `Geb/Mathlib/Logic/Equiv/Fin/Basic.lean` — choice-free product and
  exponential encodings of `Fin`. `finProdFinEquivC` and
  `finFunctionFinEquivC` are the counterparts of mathlib's
  `finProdFinEquiv` and `finFunctionFinEquiv`, which depend on
  `Classical.choice` through `Fin.divNat` and through the
  `Finset.sum` lemmas of the base-`m` digit round trips. The
  exponential is an explicit `Nat.rec` on the arity over the product
  encoding rather than digit arithmetic; `Fin.funEncodeC` and
  `Fin.funDecodeC` name its two directions, with round trips
  `Fin.funDecodeC_funEncodeC` and `Fin.funEncodeC_funDecodeC`.
  `Fin.funDecodeC` returns a function, so the recursion building it
  is re-run on each application. `Classical.choice`-free.
- `Geb/Mathlib/CategoryTheory/FinSetSkel/Shapes/Core.lean` — the
  initial and terminal objects, the binary coproducts and the binary
  products of `FinSetSkel` over `Fin` and vectors, with the content
  of their universal properties (`fromZero_uniq`, `toOne_uniq`,
  `coprodDesc_uniq`, `prodLift_uniq` and the compatibilities) stated
  in the application-normal form `f.toVec.get i`. `homEquivIdxFun`
  packages the correspondence between morphisms and index functions
  as an `Equiv` with both `ULift`s removed, so a universal property
  stated over index functions transports to one over morphisms; its
  domain transport is `Equiv.arrowCongrLeftC`, mathlib's
  `Equiv.arrowCongr` and `Equiv.piCongrLeft` family all depending on
  `Classical.choice`. `point` picks an index as a morphism out of the
  one-element object. `Classical.choice`-free.
- `Geb/Mathlib/CategoryTheory/FinSetSkel/Shapes/Instances.lean` — the
  mathlib packaging of `Shapes/Core.lean`: the chosen `terminalCone`,
  `binaryProductCone`, `initialCocone` and `binaryCoproductCocone`,
  the `cartesianMonoidalCategory` instance built from the cones by
  `CartesianMonoidalCategory.ofChosenFiniteProducts` (which supplies
  the associator, the unitors and the coherence conditions, so no
  monoidal law is proved here), `isTerminalOne`, and the colimit
  `Prop` instances `hasInitial`, `hasColimit_pair`,
  `hasBinaryCoproducts` and `hasFiniteCoproducts`.
  `HasFiniteProducts` arrives with the cartesian instance at priority
  100, and with it `HasTerminal` and `HasBinaryProducts`, so none of
  the three is registered separately. The source and test modules are
  listed in `GebMeta.classicalAllowedModules`, since
  `CartesianMonoidalCategory` depends on `Classical.choice`.
- `Geb/Mathlib/CategoryTheory/FinSetSkel/Mono.lean` —
  `FinSetSkel.mono_iff_injective`: a morphism is a monomorphism
  exactly when its vector is injective. `CategoryTheory.Mono` and
  `CategoryTheory.Category` are both axiom-free, so the statement
  belongs in the choice-free layer; the forward direction tests a
  morphism against two points and the reverse is `hom_ext`. It
  supplies the hypothesis `Vector.invOfInjective` takes, and so is a
  prerequisite of the subobject classifier rather than a
  free-standing characterisation. `Classical.choice`-free.
- `Geb/Mathlib/CategoryTheory/FinSetSkel/Exponential/Core.lean` — the
  exponential of `FinSetSkel` over carriers. The exponential object
  of `Fin m` into `Fin y` is `Fin (y ^ m)`, and `expEquivIdx` and
  `expEquivHom` give the adjunction's hom-level equivalence over
  index functions and over morphisms, with `expEquivIdx_naturality`
  its naturality in the parameter. The chain is stated over the raw
  carrier and the explicit product projections, never over `⊗` or `◁`,
  both of which elaborate through the `Classical.choice`-dependent
  `CartesianMonoidalCategory` instance. Its swap step is forced by
  the adjunction `tensorLeft X ⊣ ihom X` varying in the second
  factor while `Equiv.curry` produces the first outermost.
  `Classical.choice`-free.
- `Geb/Mathlib/CategoryTheory/FinSetSkel/Exponential/Closed.lean` —
  the monoidal packaging of `Exponential/Core.lean`: `expHomEquiv`,
  the hom-level equivalence in the form the adjunction consumes, and
  the `monoidalClosed` structure, obtained from
  `Adjunction.rightAdjointOfEquiv` and
  `Adjunction.adjunctionOfEquivRight`, which supply the functor, the
  unit, the counit and the triangle identities. `X ⊗ Z` is the object
  of length `X.len * Z.len` on the nose, so restating the equivalence
  at `X ⊗ Z ⟶ Y` transports along a definitional equality rather than
  a comparison isomorphism. `whiskerLeft_get` and
  `expHomEquiv_naturality` are content rather than packaging: left
  whiskering acts on indices by pairing the first component with the
  whiskered morphism's action on the second, and that bridge connects
  the carrier-level naturality to `F.map f`, but `◁` elaborates
  through the cartesian instance and so cannot be stated choice-free.
  The source and test modules are listed in
  `GebMeta.classicalAllowedModules`.
- `Geb/Mathlib/CategoryTheory/FinSetSkel/Equalizer/Core.lean` — the
  binary equalizers of `FinSetSkel`, as the sub-object on the indices
  at which a parallel pair agrees: `Equalizer.agree` filters
  `List.finRange X.len` by `decide (f.toVec.get i = g.toVec.get i)`,
  `Equalizer.obj` and `Equalizer.ι` are the equalizer object and its
  injection, `Equalizer.invVec` inverts the injection in one pass
  over `Vector.scatter`, and `Equalizer.lift` is the factorisation,
  with `ι_comp`, `lift_ι` and `lift_uniq` the universal property. The
  inverse is a vector of `ℕ` rather than of `Fin k`, which is
  uninhabited whenever `k = 0` and `X.len > 0` — a case any pair
  differing at every index reaches — and the `Fin k` is built at the
  lift site, where the bound lemma applies. The agreement list and
  the inverse vector are bound outside anything function-valued, a
  `let` above a lambda being re-run on each application of the
  partially applied function.
  `Classical.choice`-free.
- `Geb/Mathlib/CategoryTheory/FinSetSkel/Equalizer/Limits.lean` —
  `equalizerCone`, the mathlib packaging of the agreement sub-object, its
  injection and its factorisation as a `LimitCone (parallelPair f g)`.
  `HasEqualizers` is not registered here: it is one of the `Prop` classes
  derived once from `ElementaryTopos`, and a consumer resolves it through that
  route. The source and test modules are listed in
  `GebMeta.classicalAllowedModules`, since `LimitCone` and `parallelPair` depend
  on `Classical.choice`.
- `Geb/Mathlib/CategoryTheory/FinSetSkel/Classifier/Core.lean` — the
  subobject classifier of `FinSetSkel` over vectors. The classifying
  object is the object of length 2, and `Classifier.chi` sends the
  members of a monomorphism's image to `1` and everything else to
  `0`, with `chiVec_get_eq_one_iff` identifying the characteristic
  vector as the indicator of the image, `chi_uniq` its uniqueness
  among morphisms with that indicator, and `Classifier.pullbackLift`
  the factorisation through a monomorphism of a morphism whose image
  it contains. The orientation follows mathlib's own: `finTwoEquiv`
  is `fun i ↦ i == 1`, and `Presheaf.truth` and `Sheaf.truth` both
  pick the maximal sieve, so with truth at `1` every bridge to
  `Bool`, `decide` or `Prop` is `finTwoEquiv` composed with nothing,
  where truth at `0` would put a negation in each. The characteristic
  vector is scattered in one pass over a `Vector.replicate` rather
  than written index-by-index over a membership test, which would
  rebuild and rescan the image per index. `Classical.choice`-free.
- `Geb/Mathlib/CategoryTheory/FinSetSkel/Classifier/Instance.lean` —
  `truth`, the morphism out of the one-element object picking the
  index `1`, and `classifier`, the `Subobject.Classifier FinSetSkel`
  built by `Subobject.Classifier.mkOfTerminalΩ₀` over that object, so
  the classifier's `Ω₀` and the cartesian unit are the same object
  and their comparison is an isomorphism between an object and
  itself. `chi_iff_of_isPullback` is content rather than packaging:
  it derives the vector-level hypothesis of `Classifier.chi_uniq`
  from `IsPullback` through the pullback's universal property, which
  cannot be stated choice-free. The source and test modules are
  listed in `GebMeta.classicalAllowedModules`.
- `Geb/Mathlib/CategoryTheory/FinSetSkel/ElementaryTopos.lean` —
  `FinSetSkel.elementaryTopos`, the `ElementaryTopos FinSetSkel` instance,
  assembling unchanged the cartesian and monoidal-closed structures, the
  initial cocone, the binary-coproduct cocones, the equalizer cones, the
  coequalizer cocones and the classifier. It depends on the five
  field-supplying entries above and on the `ElementaryTopos` class entry.
  `HasInitial`, `HasBinaryCoproducts`, `HasCoequalizers` and
  `HasFiniteCoproducts` are registered by the field-supplying modules and
  resolve without it; `HasEqualizers`, `HasFiniteLimits`,
  `HasFiniteColimits` and `HasPushouts` are derived through the class and
  resolve only through the instance. The source and test modules are
  listed in `GebMeta.classicalAllowedModules`, the module inheriting its
  `Classical.choice` dependence entirely from the field terms.
- `Geb/Mathlib/CategoryTheory/FinCat/Basic.lean` —
  `CategoryTheory.FinCat`, the specification of a finite category: a
  count of objects, a count of non-identity morphisms at each pair
  (`nonIdCount`), a composition function on those morphisms (`comp`),
  and a `Bool` equation asserting associativity
  (`CategoryTheory.FinCat.assocCheckOf` and
  `CategoryTheory.FinCat.assocCheck`) that a client with a concrete
  category discharges by `rfl`. The client designates no identities:
  one is reserved at the index one past the client's range in each
  endo-hom (`CategoryTheory.FinCat.homCountOf`,
  `CategoryTheory.FinCat.embOf`, `CategoryTheory.FinCat.emb`,
  `CategoryTheory.FinCat.id`), so the identity laws
  (`CategoryTheory.FinCat.id_comp`, `CategoryTheory.FinCat.comp_id`)
  hold of the reserved index by construction and only associativity is
  checked; composition on the full hom types
  (`CategoryTheory.FinCat.compTotalOf` and
  `CategoryTheory.FinCat.compTotal`) is total and associative on all
  triples (`CategoryTheory.FinCat.compTotal_assoc`). The six unbundled
  declarations — `CategoryTheory.FinCat.homCountOf_of_ne`,
  `CategoryTheory.FinCat.homCountOf_diag`,
  `CategoryTheory.FinCat.objEq_of_le`,
  `CategoryTheory.FinCat.val_eq_of_le`,
  `CategoryTheory.FinCat.compTotalOf` and
  `CategoryTheory.FinCat.assocCheckOf` — are axiom-free.
  `CategoryTheory.FinCat.id_comp`, `CategoryTheory.FinCat.comp_id` and
  `CategoryTheory.FinCat.compTotal_assoc` depend on `propext`.
- `Geb/Mathlib/CategoryTheory/FinCat/Category.lean` —
  `CategoryTheory.FinCat.Obj`, the object type a specification
  generates: a one-field structure over `ULift (Fin S.objCount)`, a
  structure projection reducing by iota at reducible transparency,
  where a `Category` instance placed directly on `ULift` would not.
  `CategoryTheory.FinCat.Obj.category` is the generated mathlib
  `Category` instance, with objects and morphisms at independent
  universe levels `u` and `v`;
  `CategoryTheory.FinCat.Obj.decidableEqHom` supplies `DecidableEq` on
  the generated hom-sets, since instance search does not unfold
  `Quiver.Hom`. `CategoryTheory.FinCat.Obj.category` depends on
  `propext`; `CategoryTheory.FinCat.Obj.decidableEqHom` on `propext`
  and `Quot.sound`; the derived
  `DecidableEq (CategoryTheory.FinCat.Obj S)` on `Quot.sound`.
- `Geb/Mathlib/CategoryTheory/FinCat/FinCategory.lean` —
  `CategoryTheory.FinCat.Obj.finCategory`: where the object and
  morphism levels of `CategoryTheory.FinCat.Obj.category` coincide,
  the generated category is small and its objects and hom-sets are
  finite, mathlib's `CategoryTheory.FinCategory` applying at that
  coinciding level. Allowlisted for `Classical.choice`, together with
  its test parallel, in `GebMeta.classicalAllowedModules`: `Fintype`'s
  `complete` field routes membership through `Finset.instSetLike`,
  itself `Classical.choice`-dependent, so no choice of witness and no
  hand-rolled instance avoids it, and `Finite` is not an escape,
  `FinCategory`'s fields being `Fintype`s. `Obj.finCategory` depends
  on `propext`, `Quot.sound` and `Classical.choice`.
- `Geb/Mathlib/CategoryTheory/FinCat/Hom.lean` —
  `CategoryTheory.FinCat.Hom`, the specification of a functor between
  two finite-category specifications: a map on object indices
  (`objMap`), a map on client morphisms landing in the target's full
  hom type (`map`), and a `Bool` equation asserting preservation of
  composition (`CategoryTheory.FinCat.Hom.compCheckOf` and
  `CategoryTheory.FinCat.Hom.compCheck`). Preservation of identities
  is not checked: the extension of the morphism map to the full hom
  types (`CategoryTheory.FinCat.Hom.mapTotalOf` and
  `CategoryTheory.FinCat.Hom.mapTotal`) sends the reserved identity to
  the reserved identity by construction (`mapTotal_id`) and preserves
  the total composition on all pairs (`mapTotal_compTotal`).
  `CategoryTheory.FinCat.Hom.id` and `CategoryTheory.FinCat.Hom.comp`
  are the identity specification and composition of specifications,
  satisfying the unit and associativity laws as equalities of
  specifications (`id_comp`, `comp_id`, `assoc`), not merely up to
  isomorphism; `CategoryTheory.FinCat.Hom.toFunctor` is the mathlib
  functor a specification generates. `mapTotalOf`, `compCheckOf`,
  the three `mapTotal` lemmas (`mapTotal_emb`, `mapTotal_id`,
  `mapTotal_compTotal`), `Hom.id`, `Hom.comp` and `toFunctor` depend
  on `propext`; the three strict equalities `id_comp`, `comp_id` and
  `assoc` on `propext` and `Quot.sound`.
- `Geb/Mathlib/CategoryTheory/FinCat/Hom2.lean` —
  `CategoryTheory.FinCat.Hom₂`, the specification of a natural
  transformation between two functor specifications with the same
  source and target: a component at each object index, ranging over
  the target's full hom type from the outset so the identity 2-cell
  has every component an identity, and a `Bool` equation asserting
  naturality (`CategoryTheory.FinCat.Hom₂.natCheckOf` and
  `CategoryTheory.FinCat.Hom₂.natCheck`).
  `CategoryTheory.FinCat.Hom.instCategory` is the hom-category of
  2-cells under componentwise vertical composition and the identity
  2-cell; `CategoryTheory.FinCat.Hom₂.toNatTrans` is the mathlib
  natural transformation a 2-cell specification generates.
  `Hom.instCategory` depends on `propext` and `Quot.sound`;
  `natCheck_total` and `toNatTrans` on `propext`.
- `Geb/Mathlib/CategoryTheory/FinCat/Bicategory.lean` —
  `CategoryTheory.FinCat.Hom₂.whiskerLeft` and
  `CategoryTheory.FinCat.Hom₂.whiskerRight`, whiskering a 2-cell
  specification by a 1-cell specification on either side, with the ten
  coherence theorems of a bicategory (`id_whiskerLeft`,
  `comp_whiskerLeft`, `id_whiskerRight`, `comp_whiskerRight`,
  `whiskerRight_id`, `whiskerRight_comp`, `whisker_assoc`,
  `whisker_exchange`, `pentagon`, `triangle`), the associator and the
  unitors taken to be `CategoryTheory.eqToHom` at the strict
  equalities `CategoryTheory.FinCat.Hom.assoc`,
  `CategoryTheory.FinCat.Hom.id_comp` and
  `CategoryTheory.FinCat.Hom.comp_id`
  (`CategoryTheory.FinCat.Hom₂.eqToHom_app` gives their components).
  `CategoryTheory.FinCat.bicategory` packages this as a
  `Bicategory CategoryTheory.FinCat`,
  `CategoryTheory.FinCat.bicategory_strict` as its strictness (1-cell
  composition unital and associative on the nose), and
  `CategoryTheory.FinCat.category` as the resulting
  `Category CategoryTheory.FinCat`, from the strict bicategory. The
  whiskerings, `eqToHom_app`, the ten coherence theorems, and the
  three instances all depend on `propext` and `Quot.sound`.
- `Geb/Mathlib/CategoryTheory/FinCat/Decidable.lean` — decidable
  equality at each of the three levels, decided field by field and
  transported along the equality of an earlier field wherever a
  later field's type mentions it; the `Bool`-valued equation fields
  contribute no decision, being proof-irrelevant.
  `CategoryTheory.FinCat.decidableEqPiFin` decides equality of
  functions out of `Fin n` pointwise and is `scoped`, with every
  `DecidableEq` argument at a Π-type use site supplied explicitly so
  that only the innermost `DecidableEq (Fin _)` is left to instance
  resolution — `Fintype.decidablePiFintype` being a competitor at the
  same head symbol that default resolution would otherwise select;
  `CategoryTheory.FinCat.decidableEqComp` specialises it to
  composition tables at fixed counts.
  `CategoryTheory.FinCat.Hom₂.decidableEq`,
  `CategoryTheory.FinCat.Hom.decidableEq` and
  `CategoryTheory.FinCat.decidableEq` are the three levels.
  `decidableEqPiFin` and `decidableEqComp` depend on `Quot.sound`;
  `Hom.decidableEq` and `Hom₂.decidableEq` on `propext` and
  `Quot.sound`; the outer `decidableEq` on `Quot.sound`.
- `Geb/Mathlib/CategoryTheory/FinCat/Repr.lean` — `Repr` at each of
  the three levels, rendering the counts and the tables as nested
  naturals through `List.ofFn` and `Fin.val`:
  `CategoryTheory.FinCat.instRepr` renders a specification as its
  object count, its count matrix and its composition table;
  `CategoryTheory.FinCat.Hom.instRepr` renders a functor
  specification as its object map and its morphism table;
  `CategoryTheory.FinCat.Hom₂.instRepr` renders a 2-cell
  specification as its component vector. The `Bool`-validity fields
  are not rendered, carrying no information a reader of the table
  needs. All of them depend on `propext`.
- `Geb/Prototypes/PresheafIRProto/Basic.lean` — prototype of the morphism
  theory of presheaf parametric-right-adjoint functors, and of the
  constant functor at a representable. `GebProto.objEquivSigmaArityHom`
  is the p.r.a. formula of [Weber2007] as the equivalence
  `F.obj Z ≃ Σ a : F.A, ArityHom F a Z`, with the presheaf hom
  unbundled as `GebProto.ArityHom` and so free of `Classical.choice`;
  `GebProto.ObjFib`, `GebProto.objFibRestr`, `GebProto.objFibMap` and
  `GebProto.ofSigmaFib` are its `j`-fibred form
  `F Z j = Σ (a : T₁ j), Hom (E a) Z`. `GebProto.PshHom` is the
  morphism data — a `GebProto.ShapeHom`, a backward arity map, and the
  `el(T₁)` naturality of the latter across a transport along the
  former's naturality — with `GebProto.pshHomFib` its action and
  `GebProto.idPshHom` the identity. `GebProto.pshHomEquivNatFamily` is
  the representation theorem, classifying the natural families between
  two such functors by shape-map-forward and arity-map-backward data,
  with `GebProto.domHomEquivNatFamily` its domain-level warm-up and
  `GebProto.pshHomFib_objFibRestr` the content of `PshHom`'s
  `reindexCompat` clause. `GebProto.iotaPresheaf` is the functor
  constant at the representable `y j₀`, whose shape type is that
  representable's total space rather than a single shape, and
  `GebProto.isFunctorial_of_subsingletonDirection` discharges its five
  direction-side laws by `Subsingleton.elim`. No theorem here depends on
  an axiom beyond `propext` and `Quot.sound`, and no declaration depends
  on `Classical.choice`.
- `Geb/Prototypes/PresheafIRProto/Codes.lean` — prototype of the code
  combinators, the semantic counterparts of the code constructors of
  Section 6 of [HancockMcBrideGhaniMalatestaAltenkirch2013] generalized
  from families to presheaves. `GebProto.adjoinArity` is `δ`'s
  direction-adjoining half, over the shape-indexed `GebProto.ShapeArity`
  rather than an output-indexed arity, which is what keeps it free of
  transports; `GebProto.BaseArity.pullback` converts the output-indexed
  form a code carries into it, and
  `GebProto.BaseArity.isFunctorial_pullback` is why a code's `δ` need
  not mention its subcode's shapes. `GebProto.elCategory` is the
  category of elements of a presheaf on `J`, used as a base category,
  and `GebProto.sigmaPsh` the `σ` case pushing a functor over it forward
  along the projection, its five non-inherited laws being
  `GebProto.sigmaPsh_shapeRestr_id` through
  `GebProto.sigmaPsh_reindex_comp`. `GebProto.delta` carries both the
  decoding presheaf `GebProto.decPresheaf` and the arity
  `GebProto.decArity` indexed by its elements. `GebProto.codePFunctor`
  is the polynomial functor on `Cat` whose W-type `GebProto.Code` is the
  code type, with `GebProto.praCode` and `GebProto.deltaCode` its two
  constructors and `GebProto.interp` the fold; `GebProto.interp_praCode`
  and `GebProto.interp_deltaCode` are the computation rules, each
  definitional. `GebProto.praCodeOf` names the leaf as a section of
  `interp`, and `GebProto.leftInverse_interp_praCodeOf` with
  `GebProto.surjective_interp` state that the interpretation retracts
  onto it, so the codes denote exactly the presheaf p.r.a. functors over
  `GebProto.ElObj D` at the universes `CodeShape` pins;
  `GebProto.interp_praCode_interp` is the corresponding statement that
  `δ` adds no functor the leaf does not already supply. No theorem here
  depends on an axiom beyond `propext` and `Quot.sound`, and no
  declaration depends on `Classical.choice`.
- `Geb/Prototypes/PresheafIRProto/Functor.lean` — the parts of the
  prototype that write in a functor category, which
  `CategoryTheory.Functor.category` makes `Classical.choice`-dependent,
  so this module alone of the three is on
  `GebMeta.classicalAllowedModules`.
  `GebProto.arityHomEquivNatTrans` bundles the unbundled arity hom as a
  `CategoryTheory.NatTrans` — the identity on both sides, a `NatTrans`
  being its `app` field together with `naturality` — and
  `GebProto.objEquivSigmaHom` transports the core's
  `GebProto.objEquivSigmaArityHom` along it, so no part of the p.r.a.
  formula is re-proved. `GebProto.arityPresheafHomAtUB` and
  `GebProto.arityPresheafHomULifted` record the universes at which the
  bundled hom is formable, and `GebProto.BaseArity.functor` bundles an
  output-indexed arity as a functor `J ⥤ (Iᵒᵖ ⥤ Type uB)`, its two
  functor laws proved here rather than transported. The module declares
  no theorems, and every declaration in it depends on `propext`,
  `Classical.choice` and `Quot.sound`.
- `Geb/Prototypes/PresheafUniverse/Basic.lean` — prototype of the
  dependent-type universe of [GhaniNordvallForsbergMalatesta2015] as a
  presheaf polynomial endofunctor, in place of the inductive-recursive
  presentation of `Geb/Mathlib/Data/PFunctor/IndRec/Universes.lean`. The
  base category is the preorder on `Fin 2`, that is, the walking arrow:
  a presheaf on it is a map from terms to codes, so the decoding of a
  code is the fiber of that map over it rather than a function into a
  universe of types, and the functor is an endofunctor on a presheaf
  category rather than on a slice of `Type` over itself.
  `GebProto.PresheafUniverse.Shp` is the shape type — the base-type code,
  the two binder codes, one term shape per element of the base type, and
  the pair term — and `GebProto.PresheafUniverse.Dir` its arities, both
  finite. `GebProto.PresheafUniverse.codeShp` and
  `GebProto.PresheafUniverse.codeDir` are the shape and direction
  restrictions to the code object, `GebProto.PresheafUniverse.reindexDir`
  the arity reindexing along them, and
  `GebProto.PresheafUniverse.universeFunctor` the resulting
  `PresheafPFunctor`, with `GebProto.PresheafUniverse.finiteUniverse` its
  finiteness evidence, so its W-type fibers are decided by
  `FinitePresheafPFunctor.memWBool`. Because an arity is fixed
  independently of the input presheaf, the family a `sigma` or `pi` code
  carries in the inductive-recursive presentation is not expressible: the
  two binder codes take a single subcode in each argument and so denote
  the non-dependent product and function space, and `pi` has no
  introduction shape. What the finite arities do capture is the family
  evaluated at a term, through the naturality of a direction assignment.
  No theorem here depends on an axiom beyond `propext` and `Quot.sound`,
  and no declaration depends on `Classical.choice`.
- `Geb/Prototypes/PresheafUniverse/Trees.lean` — the codes and terms of
  that universe as W-trees. `GebProto.PresheafUniverse.node` builds an
  admissible tree, `GebProto.PresheafUniverse.baseCode`,
  `GebProto.PresheafUniverse.sigmaCode` and
  `GebProto.PresheafUniverse.piCode` the codes, and
  `GebProto.PresheafUniverse.litTerm` with
  `GebProto.PresheafUniverse.pairTerm` the terms.
  `GebProto.PresheafUniverse.typeOf` is the root-restriction along the
  walking arrow's non-identity morphism
  `GebProto.PresheafUniverse.arrowHom`, that is, the typing map;
  `GebProto.PresheafUniverse.typeOf_litTerm` and
  `GebProto.PresheafUniverse.typeOf_pairTerm` compute it on the two term
  constructors, the latter being the statement that the presheaf
  restriction of a pair is the `sigma` code of its components' types.
  Hereditary naturality of a term tree is its well-typedness, which the
  mirror `GebTests/Prototypes/PresheafUniverse/Trees.lean` exhibits by
  deciding fiber membership for a well-typed and an ill-typed pair. No
  theorem here depends on an axiom beyond `propext` and `Quot.sound`, and
  no declaration depends on `Classical.choice`.
- `Geb/Prototypes/FamBoundary.lean` — where the free coproduct completion
  `Fam(C)` sits inside `PSh(C)`, which is what decides whether a universe built
  over presheaves can be read back as a family of codes.
  `GebProto.FamBoundary.famPsh` is a family of objects as the coproduct of
  representables `Σ_u y(d u)` and `GebProto.FamBoundary.IsFamPsh` membership in
  the image, as an unbundled natural isomorphism so that no hom of a functor
  category is named. `GebProto.FamBoundary.isFamPsh_praPsh` is the positive
  result: a sum over shapes of a representable times a set — the shape of the
  p.r.a. formula's value — is a family presheaf whatever the set, the free
  coproduct completion being closed under set-indexed coproducts. So the
  coercion multiplicity of `Geb/Prototypes/FinCardUniverse/Value.lean` is no
  obstruction to restricting; it lands in the code type. What obstructs is the
  shape presheaf, `T₁` being `T(1)`:
  `GebProto.FamBoundary.isFamPsh_topPsh_of_terminal` shows the terminal presheaf
  is a family presheaf when the base has a terminal object, and
  `GebProto.FamBoundary.not_isFamPsh_topPsh` shows it is not over the walking
  parallel pair, which has none — `GebProto.FamBoundary.isEmpty_one_to_zero` and
  `GebProto.FamBoundary.left_ne_right` being why neither of its objects is
  terminal. The category of elements of the terminal presheaf is the base
  itself, so these are the general criterion — a presheaf lies in `Fam(C)`
  exactly when every connected component of its category of elements has a
  terminal object — read at the terminal presheaf; the general criterion is not
  formalized. `GebProto.FamBoundary.universalElement` and
  `GebProto.FamBoundary.IsUniversalElement` name the element an inductive-recursive
  constraint would ask a direction for — the code with the identity, terminal in
  its component — and `GebProto.FamBoundary.isUniversalElement_famMorApp` is its
  stability, on exactly the morphisms of families
  (`GebProto.FamBoundary.FamMor`) whose decoding comparisons are transports:
  the split cartesian fragment, which is Dybjer and Setzer's setting.
  `GebProto.FamBoundary.IsSplitCoercion` weakens the constraint to "the coercion
  is a split epimorphism" and
  `GebProto.FamBoundary.isSplitCoercion_famMorApp` shows it stable under
  morphisms whose decoding comparisons are split epimorphisms, with
  `GebProto.FamBoundary.isSplitCoercion_of_isUniversalElement` showing the weakening
  proper — a constraint short of universality that survives non-invertible
  morphisms, over the same class `Geb/Prototypes/UniverseVariance/` shows both
  type formers act along. No theorem here depends on an axiom beyond `propext`
  and `Quot.sound`, and no declaration depends on `Classical.choice`.
- `Geb/Prototypes/FiniteChoice.lean` — finite choice and congruence in
  finitely many arguments, without `Classical.choice`.
  `GebProto.exists_forall_of_finEnum` gives finitely many existence statements
  a common witness function, by recursion on a `FinEnum` enumeration, and
  `GebProto.eqvGen_of_update` states that a function of finitely many
  arguments that relates its values before and after replacing one argument
  by a related one respects the equivalence relations generated, the
  arguments being replaced one at a time. `GebProto.finEnumBool` and
  `GebProto.finEnumPEmpty` and `GebProto.finEnumPUnit` enumerate the
  booleans, the empty type and the one-element type, and
  `GebProto.update_update` and `GebProto.update_apply_self` reprove two laws
  of `Function.update` whose mathlib proofs depend on `Classical.choice`;
  `GebProto.update_apply_of` states a property of every value of an update
  from the property of the new value and of the old ones. The
  mirror `GebTests/Prototypes/FiniteChoice.lean` applies the congruence to the
  sum of a pair of naturals.
- `Geb/Prototypes/PHOAS/` — polynomial profunctors with polynomial
  directions, their pointwise CSLib free monads, and the end of those
  monads as compatible families. `Basic.lean` proves the fixed-parameter
  unfolding and unique fold, and decomposes the end into a uniform
  operation and coherent children. `Scoped.lean` curries each direction
  polynomial to identify those children with terms scoped by its binder
  arities. With contexts and binder arities in the quantified universe,
  `Scoped.unfold` gives the whole family's recursive equation: a context
  variable or an operation with children in the contexts extended by their
  binder arities. `Initial.lean` proves structural recursion by erasing
  variables to the singleton type, and supplies unique folds, their
  fusion law, and compatibility with context renaming. `Category.lean`
  packages the whole scoped family as the initial algebra of the
  binding-signature endofunctor on context functors, following the
  binding-signature formulation of [FiorePlotkinTuri1999] with arbitrary
  arities. Its empty-context component is the original closed end.
  `Algebra.lean` defines the derived profunctors
  `H(X, Y) = P(Y, X) → Y` and `K(X, Y) = X → P(X, Y)` and their
  diagonal elements and morphisms. It obstructs initiality for inhabited
  `H`-algebras by constructing two distinct morphisms into a tagged copy.
  `Category.lean` identifies the compatible families with
  mathlib's explicit end and supplies its limiting-wedge property; the
  category of diagonal elements has neither an initial nor a terminal
  object when there are distinct operation positions. `Kmett.lean`
  models application and abstraction from [Kmett2013], proves the closed
  equation `E ≃ (E × E) ⊕ Scoped PUnit`, and proves that no type `X`
  satisfies `P(X, X) ≃ X`. Its derived algebra category has no initial
  object; `Dual.lean` uses two-state coalgebras to prove that the derived
  coalgebra category has no terminal object. `Cofree.lean` uses the labelled
  M-type and
  proves that its diagonal families are empty, since the empty-type
  component would have an empty root label.
  `GebTests/Prototypes/PHOAS.lean` executes the folds and scoped destructor,
  including interpretations that distinguish bound and free variables.
- `Geb/Prototypes/QuotientPRA/Basic.lean` — proof-relevant relations internal
  to the presheaves on a category `I`, as presheaves on
  `I × WalkingParallelPair`: terms over `(i, zero)`, witnesses over
  `(i, one)`, and the two restrictions along `zero ⟶ one` as a witness's
  source and target. `GebProto.QuotientPRA.coeq` is the quotient of such a
  graph, at each object the `Function.Coequalizer` of the endpoint maps, whose
  restriction maps descend because restriction acts on witnesses.
  `GebProto.QuotientPRA.discrete` is the discrete graph on a presheaf on `I`,
  whose endpoint maps are identities, and
  `GebProto.QuotientPRA.coeqHomEquiv` the adjunction between the two:
  morphisms from the quotient of a graph to `P` correspond to morphisms from
  the graph to the discrete graph on `P`. `GebProto.QuotientPRA.coeqMk_eq_iff`
  states that two terms have the same class exactly when the equivalence
  relation the witnesses generate relates them. No declaration here depends
  on `Classical.choice`.
- `Geb/Prototypes/QuotientPRA/W.lean` — quotient presheaf polynomial
  functors: presheaf polynomial endofunctors over `I × WalkingParallelPair`,
  whose W-types build terms and witnesses of equality between them together,
  a witness constructor's endpoints being term constructors applied to its
  arguments, and a witness between dependent terms restricting to a witness
  between their indices. `GebProto.QuotientPRA.quotient` is the quotient of
  the W-type by its witnesses, a presheaf on `I` whose values are `Quot`
  types, and `GebProto.QuotientPRA.intro` its term constructors. A model is a
  presheaf with an algebra structure on its discrete graph, which interprets
  the endpoints of every witness constructor equally
  (`GebProto.QuotientPRA.model_sound`); the eliminator
  `GebProto.QuotientPRA.elim` into a model is the transpose across
  `coeqHomEquiv` of the W-type's eliminator into the discrete graph, with
  computation rule `GebProto.QuotientPRA.elim_intro`. That the quotient is
  itself a model needs representatives chosen for the arguments of a
  constructor, which for infinitary arities requires a choice principle
  ([FiorePittsSteenkamp2020], [Dijkstra2017]); it is established for
  finitary functors with free arities and congruences in
  `Geb/Prototypes/QuotientPRA/InitialModel.lean`.
  `GebProto.QuotientPRA.IsModelHom` is a morphism of models. No declaration
  here depends on `Classical.choice`.
- `Geb/Prototypes/QuotientPRA/Obstruction.lean` — why reflexivity,
  symmetry, transitivity and transport are not witness or term constructors
  of fixed shape. `GebProto.QuotientPRA.head_map` states that the root shape
  of a restricted tree of a carrier presheaf, the W-type or the M-type of a
  presheaf polynomial endofunctor, is `shapeRestr` of the root shape, so a
  family of trees of one root shape restricts to a family of one root shape
  (`GebProto.QuotientPRA.head_map_of_head_eq`). The constructors named
  require endpoints or indices that are their own arguments, so
  `GebProto.QuotientPRA.no_uniform_refl`,
  `GebProto.QuotientPRA.no_uniform_symm`,
  `GebProto.QuotientPRA.no_uniform_trans` and
  `GebProto.QuotientPRA.no_uniform_transport` exclude each once two
  arguments differ in root shape, in the inductive and the coinductive
  variant alike. No declaration here depends on `Classical.choice`.
- `Geb/Prototypes/QuotientPRA/FreeArity.lean` — presheaf polynomial
  endofunctors whose arities are coproducts of representable presheaves.
  `GebProto.QuotientPRA.FreeArity` gives each shape arguments over objects,
  the restriction of shapes along morphisms, and the reindexing of a
  restricted shape's arguments into the shape's arguments, each with a
  morphism between their objects. `GebProto.QuotientPRA.FreeArity.toPresheaf`
  builds the functor from the laws of the shape restriction and the argument
  reindexing, the direction laws and the naturality of reindexing holding for
  every instance. `GebProto.QuotientPRA.FreeArity.freeNode` is the node with
  given argument values, `GebProto.QuotientPRA.FreeArity.eq_freeNode` states
  that every node is of that form, and
  `GebProto.QuotientPRA.FreeArity.map_freeNode` restricts it by restricting the
  values along the reindexing morphisms.
  `GebProto.QuotientPRA.FreeArity.W_induction` is induction on the W-type over
  the nodes of the shapes. No declaration here depends on `Classical.choice`.
- `Geb/Prototypes/QuotientPRA/Signature.lean` — the quotient presheaf
  polynomial functor of a signature with one-step equations, over the
  one-object base: `GebProto.QuotientPRA.Signature.Equations` are equations
  each of whose sides is an operation applied to variables, and
  `GebProto.QuotientPRA.Signature.qpra` adds to them their reversed
  orientations and a congruence for every operation, the part of the
  congruence closure that witness constructors can express. An algebra of
  the signature satisfying the equations is a model
  (`GebProto.QuotientPRA.Signature.model`), with eliminator
  `GebProto.QuotientPRA.Signature.lift` and computation rule
  `GebProto.QuotientPRA.Signature.lift_intro`. The mirror
  `GebTests/Prototypes/QuotientPRA/CommTree.lean` builds binary trees modulo
  commutativity and counts leaves through the eliminator, and
  `GebTests/Prototypes/QuotientPRA/Directions.lean` builds, over the walking
  arrow, the leaf directions of those trees, whose witness between two
  directions lies over the commutativity witness between their trees, and
  eliminates into a model that gives a direction its depth. No declaration
  here depends on `Classical.choice`.
- `Geb/Prototypes/QuotientPRA/Congruence.lean` — reflexivity and
  congruence for quotient presheaf polynomial functors with free arities over
  any category of sorts. `GebProto.QuotientPRA.HasCongruences` states that
  every term constructor, applied to the endpoints of witnesses between its
  arguments, gives the endpoints of one witness, for term constructors whose
  arguments are terms (`GebProto.QuotientPRA.TermArguments`). For finitely
  many arguments, enumerated by `FinEnum`, `GebProto.QuotientPRA.exists_refl`
  builds a reflexivity witness of every term, and
  `GebProto.QuotientPRA.unit_mk_congr` states that the term constructors
  respect classes, the arguments being replaced one at a time
  (`GebProto.eqvGen_of_update`). No declaration here depends on
  `Classical.choice`.
- `Geb/Prototypes/QuotientPRA/InitialModel.lean` — the quotient W-type of a
  quotient presheaf polynomial functor with free finitary arities, term
  arguments and congruences is the initial model, over any category of sorts.
  `GebProto.QuotientPRA.quotientModel` is its algebra: a term constructor
  applied to classes through `Quotient.listChoice`, and a node over the
  witnesses sent to the value of its source endpoint. The unit is a morphism
  of algebras (`GebProto.QuotientPRA.quotientModel_unit`), and the eliminator
  is a morphism of models (`GebProto.QuotientPRA.isModelHom_elim`) and the
  only one (`GebProto.QuotientPRA.eq_elim`), which
  `GebProto.QuotientPRA.existsUnique_isModelHom` states together. The mirror
  `GebTests/Prototypes/QuotientPRA/Directions.lean` applies it to the leaf
  directions in commutative trees over the walking arrow. No declaration here
  depends on `Classical.choice`.
- `Geb/Prototypes/QuotientPRA/Initial.lean` — for a signature whose
  operations have finitely many arguments, enumerated by `FinEnum`, and
  one-step equations with finitely many variables, the quotient of
  `GebProto.QuotientPRA.Signature.qpra` is the initial algebra satisfying the
  equations, as the one-sorted instance of
  `Geb/Prototypes/QuotientPRA/InitialModel.lean`: the operations take terms
  (`GebProto.QuotientPRA.Signature.termArguments`) and have the congruences
  `GebProto.QuotientPRA.Signature.qpra` adds
  (`GebProto.QuotientPRA.Signature.hasCongruences`), and
  `GebProto.QuotientPRA.Signature.opQ` is the quotient's algebra at an
  operation. The classes satisfy the equations
  (`GebProto.QuotientPRA.Signature.satisfies_opQ`), and the eliminator is a
  morphism of algebras out of them
  (`GebProto.QuotientPRA.Signature.lift_opQ`) and the only one
  (`GebProto.QuotientPRA.Signature.eq_lift`). The mirror
  `GebTests/Prototypes/QuotientPRA/CommTree.lean` applies this to binary trees
  modulo commutativity. No declaration here depends on `Classical.choice`.
- `Geb/Prototypes/LargeIR/Basic.lean` — a slice polynomial functor
  `Type/X → Type/Y` transcribed into a presheaf polynomial endofunctor on the
  walking arrow, whose presheaves are `Fam(Type)`, and what the transcription
  computes. `GebProto.LargeIR.arrowPsh` places `Y` at level `0`, the shapes
  at level `1`, and gives every shape the constant direction presheaf `X` at
  level `0`; `GebProto.LargeIR.objEquiv` computes its value at a presheaf `Z`
  as `GebProto.LargeIR.Levels`: level `0` is `Y × (X → Z 0)`, and level `1`
  over `(y, f₀)` is the slice functor at the pullback
  `GebProto.LargeIR.pullbackAlong` of `Z 1 → Z 0` along `f₀`. The base map is
  free because a polynomial functor on `Fam(Type)` sees the base of its
  argument only through homs into it, so the transcription is the left Kan
  extension of the slice functor along the fibre inclusion `Type/X → Fam(Type)`
  and not the slice functor itself; the surviving `Σ (f₀ : X → Z 0)` is the
  `δ` constructor of large inductive-recursive codes, with `X` the arity and
  `Z 0` the universe. `GebProto.LargeIR.pullbackIdEquiv` identifies the
  level-`1` fibre over `(y, id)` at an input `GebProto.LargeIR.ofSlice p` with
  the slice functor's value, `GebProto.LargeIR.cmp` is the comparison map,
  `GebProto.LargeIR.map_cmp` its naturality in the object of `Type/X`, and
  `GebProto.LargeIR.toLevels_objRestr_cmp` that its image restricts along
  `0 ⟶ 1` to `(y, id)`. `GebProto.LargeIR.isNatural_iff` reduces naturality of
  a direction assignment over the walking arrow to its equation along the one
  non-identity morphism. The mirror `GebTests/Prototypes/LargeIR/Basic.lean` computes
  the value at an object `Fin 3 → Bool` for the functor `A ↦ A true × A false`,
  including a level-`1` element over the base map `not`, which the slice
  functor alone cannot express. No declaration depends on `Classical.choice`.
- `Geb/Prototypes/LargeIR/Code.lean` — that transcription read back as a large
  inductive-recursive code in the repository's `IndRec.IR` at index type
  `Type`. `GebProto.LargeIR.code` is
  `σ Y (fun y ↦ δ X (fun A ↦ ι (fibreValue P y A)))`, whose `σ` contributes the
  output index, whose `δ` contributes the base map as the `δ` rule's assignment
  `g : A → U`, and whose `ι` decodes to `GebProto.LargeIR.fibreValue`, the slice
  functor's fibre applied to the decoded family. `GebProto.LargeIR.famOfPsh` is
  the family `(U, T)` of a walking-arrow presheaf and
  `GebProto.LargeIR.pshOfFam` the presheaf of a family;
  `GebProto.LargeIR.PshEquiv` is an isomorphism of walking-arrow presheaves,
  unbundled so that no functor category is named.
  `GebProto.LargeIR.arrowPshCodeEquiv` is the isomorphism of the transcription's
  output presheaf with the presheaf of `IndRec.IR.interpObj` of the code at the
  family of the input, composed from `GebProto.LargeIR.objPresheafEquiv`, the
  output presheaf as `GebProto.LargeIR.levelsPsh`, and
  `GebProto.LargeIR.levelsCodeEquiv`. The agreement is at the level of objects:
  `CategoryTheory.FreeCoprodCompDisc` completes `Type` as a discrete category,
  whose morphisms compare decodings by equality, so the morphism action of
  large inductive-recursive definitions, which compares them by functions, is
  outside what it expresses. The mirror `GebTests/Prototypes/LargeIR/Code.lean`
  reads the two elements of the `Basic` mirror through the isomorphism as the
  `δ` assignments `id` and `not` with their decoded fibres. No declaration
  depends on `Classical.choice`.
- `Geb/Prototypes/LargeIR/Morphism.lean` — the agreement extended to
  morphisms. `GebProto.LargeIR.FamHom` is a morphism of `Fam(Type)` proper, a
  map of index types with a map of decodings over it, and
  `GebProto.LargeIR.codeMap` the action of the code's interpretation on it:
  the `δ` assignment is postcomposed with the map of index types and the
  decoding carried along by `GebProto.LargeIR.fibreValueMap`, the
  functoriality of the slice functor's fibre in the family, which is the
  positivity of the code's continuation; `GebProto.LargeIR.codeMap_id` and
  `GebProto.LargeIR.codeMap_comp` are its functor laws.
  `GebProto.LargeIR.arrowHom` is the walking-arrow presheaf morphism of a
  commuting square over a base change, through which
  `GebProto.LargeIR.natTransOfFamHom` and `GebProto.LargeIR.famHomOfNatTrans`
  pass between morphisms of presheaves and of families.
  `GebProto.LargeIR.base_map` and `GebProto.LargeIR.total_map` are the
  naturality of `GebProto.LargeIR.arrowPshCodeEquiv` in the input presheaf,
  the transcription's `PresheafPFunctor.mapPresheaf` on one side and the
  code's action on the other, so that the two are the same functor on
  `Fam(Type)` up to the isomorphism; both are proved on the inverse
  equivalences, where the sides agree by unfolding. The mirror
  `GebTests/Prototypes/LargeIR/Morphism.lean` applies the naturality to the
  square over `not`, which sends the `δ` assignment `id` to `not`. No
  declaration depends on `Classical.choice`.
- `Geb/Prototypes/LargeIR/Grothendieck.lean` — `Fam(Type)` as the
  contravariant Grothendieck construction `GebProto.LargeIR.FamGr` of
  `GebProto.LargeIR.famFib`, the functor `Typeᵒᵖ ⥤ Cat` sending an index type
  to the category of families over it and a map of index types to
  precomposition, `CategoryTheory.Pi.comap`, which is strictly functorial.
  `GebProto.LargeIR.objGrEquiv` identifies its objects with
  `CategoryTheory.FreeCoprodCompDisc` at `Type` and
  `GebProto.LargeIR.homGrEquiv` its morphisms with
  `GebProto.LargeIR.FamHom`; `GebProto.LargeIR.codeFunctor` packages the
  code's action as an endofunctor of the construction, its laws holding by
  `rfl`. The module names `CategoryTheory.Cat` and so depends on
  `Classical.choice`; it and its mirror
  `GebTests/Prototypes/LargeIR/Grothendieck.lean` are listed in
  `GebMeta.classicalAllowedModules`, the choice-free content being in
  `Morphism.lean`.
- `Geb/Prototypes/LargeIR/General.lean` — the general case: which presheaf
  polynomial endofunctors on the walking arrow are codes.
  `GebProto.LargeIR.elemEquiv` computes the value of any such functor at a
  walking-arrow presheaf in dependent-type terms, as a shape, a base
  assignment of its level-`0` directions in `Z 0`, and an assignment of its
  level-`1` directions in the fibres over the base assignment at the
  restricted directions; `GebProto.LargeIR.objLevel` splits it by level and
  `GebProto.LargeIR.objLevel_objRestr` computes the restriction on it. The
  code exists under `GebProto.LargeIR.BaseCartesian`, that the reindexing of
  level-`0` directions from a level-`1` shape's restriction is a bijection: it
  is `GebProto.LargeIR.genCode`: a `σ` over the level-`0` shapes `a`, then
  `δ (D₀ a)`, then a `σ` over `Π d : D₁ a, A (ρ d)`, then `ι` of the fibre,
  with `GebProto.LargeIR.genFibre` the level-`1` shapes over a level-`0` shape
  carrying assignments that restrict to `w`, and
  `GebProto.LargeIR.genCodeEquiv` the isomorphism of the functor's output
  presheaf with the presheaf of the code's interpretation.
  `GebProto.LargeIR.arrowPshBaseCartesian` exhibits the transcription of a
  slice polynomial functor as an instance. The condition is not an artefact:
  without it a level-`1` shape carries a level-`0` direction whose value is an
  element of the index type unconstrained by the level-`0` element below, so
  the fibre has the index type as a factor, which the interpretation of no
  code has, decodings mentioning the index type only through the decoded
  family; that argument is stated in the module and not formalized. The
  mirror `GebTests/Prototypes/LargeIR/General.lean` reads the two elements of
  the `Basic` mirror through the general isomorphism. No declaration depends
  on `Classical.choice`.
- `Geb/Prototypes/LargeIR/Binder.lean` — why a universe's dependent-product
  former is not a walking-arrow presheaf polynomial functor. The former's code
  `δ 1 (fun T₀ ↦ δ (T₀ ()) (fun T₁ ↦ ι (Π T₁)))` has a `δ` whose arity is a
  decoding, and on families it is `(U, T) ↦ Σ a, Σ (b : T a → U), Π x, T (b x)`,
  contravariant in the fibre `T a`, which is the variance that confines the
  large inductive-recursive interpretation to `Fam(Cᵒᵖ)` or groupoids and
  made `Geb/Prototypes/PresheafIRUniv/` take binary formers.
  `GebProto.LargeIR.PiFormerValue` is the former's level-`1` value at a
  walking-arrow presheaf, `GebProto.LargeIR.termsPsh` the presheaf with one
  code and `n` terms, at which `GebProto.LargeIR.piFormerEquiv` computes the
  value as `Fin n → Fin n`, and `GebProto.LargeIR.not_piFormer` shows no
  walking-arrow presheaf polynomial functor has level-`1` values in bijection
  with the former's at every such presheaf, the bijections at `n = 0` and
  `n = 1` forcing a single level-`1` shape without level-`1` directions, whose
  value at `n = 2` is a point. The mirror
  `GebTests/Prototypes/LargeIR/Binder.lean` computes the former's value on the
  swap of two terms and applies the theorem to the transcription of a slice
  polynomial functor. No declaration depends on `Classical.choice`.
- `Geb/Prototypes/LargeIR/Product.lean` — the walking arrow over an index
  type. `GebProto.LargeIR.Product.Idx` is the category of pairs of a level and
  an index, ordered by level with the index fixed, whose presheaves are
  `X`-indexed families of arrows, the objects `(U : X → Type, T : Π x, U x → Type)`
  of indexed induction-recursion; a direction at `(j, x)` names its index by
  its object and only an element of `U x` through a function.
  `GebProto.LargeIR.Product.elemEquiv` computes the value of any presheaf
  polynomial functor out of it in dependent-type terms, with
  `GebProto.LargeIR.Product.isNatural_iff` reducing naturality to the fibre
  condition at each index. `GebProto.LargeIR.Product.prodPsh` transcribes a
  slice polynomial functor `Type/X → Type/Y` with a base that is constantly a
  point, `GebProto.LargeIR.Product.ofSliceX` embeds `Type/X`, and
  `GebProto.LargeIR.Product.levelOneEquiv` identifies the transcription's
  level-`1` value at an embedded object over `(1, y)` with the slice functor's
  value over `y` on the nose, `GebProto.LargeIR.Product.map_cmp` naturally in
  the object. For an endofunctor `GebProto.LargeIR.Product.wFixed` exhibits the
  slice W-type `SlicePFunctor.W` as a fixed point of the transcription, so the
  iteration on the initial object of `Type/X`, which stays over the point, is
  the iteration of the slice functor: what the walking arrow alone could not
  do, the product does, while keeping the base as data. The mirror
  `GebTests/Prototypes/LargeIR/Product.lean` reads two alternating chains over
  `Bool` through the fixed-point isomorphism. No declaration depends on
  `Classical.choice`.
- `Geb/Prototypes/FinCardUniverse/Restriction.lean` — the universe functor's
  value read back as a family of codes.
  `GebProto.FinCardUniverse.shapePshEquiv` identifies the shape type as the
  total space of the family presheaf on `GebProto.FinCardUniverse.Code` with
  decoding `GebProto.FinCardUniverse.out`, which is the hypothesis
  `GebProto.FamBoundary.isFamPsh_praPsh` needs;
  `GebProto.FinCardUniverse.arityPshEquiv` does the same for each arity, so both
  halves of the functor's data are coproducts of representables and strictness
  fails all the same — the coercion enters when mapping into the input, not from
  the shapes or arities. And
  `GebProto.FinCardUniverse.universalShape` names the shape carrying the identity
  — the terminal object of that component of the elements.
  `GebProto.FinCardUniverse.famCode` and `GebProto.FinCardUniverse.famDec` are
  the resulting codes and decoding: a code former together with an arity hom,
  decoding by the former alone. `GebProto.FinCardUniverse.famDec_eq` is the
  point — the decoding does not mention the arity hom, so two codes with the
  same former decode alike however differently they bind, which is what
  separates the value from an inductive-recursive family. No theorem here
  depends on an axiom beyond `propext` and `Quot.sound`, and no declaration
  depends on `Classical.choice`.
- `Geb/Prototypes/FinCardUniverse/Basic.lean` — prototype of the same
  universe over a base category that is not discrete: `Card`, the finite
  cardinals with functions between their elements as morphisms.
  `GebProto.FinCardUniverse.Code` is the code formers — one nullary former
  per object and one binder former at an object and a family of objects
  indexed by its elements — with `GebProto.FinCardUniverse.Idx` and
  `GebProto.FinCardUniverse.bound` its arity's representable summands and
  the objects those are indexed by. `GebProto.FinCardUniverse.Shp` and
  `GebProto.FinCardUniverse.Dir` are the total spaces of the shape presheaf
  `Σ_c y(out c)` and the arity presheaf `Σ_k y(bound c k)`, so every
  restriction map is precomposition and the seven laws
  (`GebProto.FinCardUniverse.directionRestr_id_law` through
  `GebProto.FinCardUniverse.reindex_comp_law`) are the category laws.
  `GebProto.FinCardUniverse.universeFunctor` is the resulting
  `PresheafPFunctor`, parameterized by the type former, and
  `GebProto.FinCardUniverse.sigmaUniverse` and
  `GebProto.FinCardUniverse.piUniverse` its two instances, which differ only in
  the shape-output map `q`. The base is defined here rather than taken to be
  `Geb/Mathlib/CategoryTheory/FinSetSkel`, which has the same objects: that
  category seals `FinSetSkel.Hom` `irreducible` so morphism equality is
  decidable without `Classical.choice`, and the seal blocks the definitional
  associativity the arity reindexing and the `ReindexId` and `ReindexComp`
  transports rely on. No theorem here depends on an axiom beyond `propext` and
  `Quot.sound`, and no declaration depends on `Classical.choice`.
- `Geb/Prototypes/FinCardUniverse/Value.lean` — what that functor computes.
  `GebProto.FinCardUniverse.famPresheaf` embeds a family of codes as the
  coproduct of representables `Σ_u y(d u)`, and
  `GebProto.FinCardUniverse.arityHomEquiv` computes the arity homs into it: one
  code and one morphism `bound k ⟶ d u` per summand, where the
  inductive-recursive presentation over a discrete base has an equality.
  `GebProto.FinCardUniverse.junkArity` is the consequence — a binder shape
  declaring the empty object accepting a code that denotes the singleton,
  `GebProto.FinCardUniverse.junk_decoding_ne` — with
  `GebProto.FinCardUniverse.junkObj` the element of the functor's value it
  gives through the p.r.a. formula and
  `GebProto.FinCardUniverse.out_emptyBind` the statement that the object the
  resulting code decodes to is fixed by the shape's declaration rather than by
  the code bound. `GebProto.FinCardUniverse.sigmaFormer_covariant` and
  `GebProto.FinCardUniverse.piFormer_not_covariant` reproduce Example 3.6 of
  [GhaniNordvallForsbergMalatesta2015] at the smallest scale that hosts it: the
  empty dependent product is the singleton and the dependent product of the
  counterexample family is empty, so the covariant action the dependent-product
  former would need is a map from the singleton to the empty object. No theorem
  here depends on an axiom beyond `propext` and `Quot.sound`, and no
  declaration depends on `Classical.choice`.
- `Geb/Prototypes/UniverseVariance/Basic.lean` — which morphisms of the
  decoding category the universe's type formers are functorial along. Example
  3.6 of [GhaniNordvallForsbergMalatesta2015] rules out all functions and
  answers with the groupoid of isomorphisms; this module records that
  invertibility is more than the interpretation needs.
  `GebProto.UniverseVariance.Split` is a function with a chosen section,
  composing contravariantly in the sections
  (`GebProto.UniverseVariance.Split.id_comp`,
  `GebProto.UniverseVariance.Split.comp_id`,
  `GebProto.UniverseVariance.Split.comp_assoc`).
  `GebProto.UniverseVariance.sigmaMap` is the dependent-sum former's action,
  which needs no backward map, and `GebProto.UniverseVariance.piMap` the
  dependent-product former's, which runs the reindexing backwards along the
  chosen section and transports along the right-inverse witness — the same move
  the discrete case makes along an equality of decodings.
  `GebProto.UniverseVariance.piMap_id` and
  `GebProto.UniverseVariance.piMap_comp` are its functor laws, which is the
  claim; `GebProto.UniverseVariance.not_piMap` is the counterexample along an
  arbitrary function, the one `Geb/Prototypes/FinCardUniverse/Value.lean`
  reproduces in its finite model, where
  `GebProto.FinCardUniverse.counterMap_not_split` records that the morphism
  there admits no section. `GebProto.UniverseVariance.Split.ofEquiv` places the
  groupoid inside the class and the mirror
  `GebTests/Prototypes/UniverseVariance/Basic.lean` exhibits a split
  epimorphism that is not injective, so the containment is strict in both
  directions. `GebProto.UniverseVariance.twIdEquivSplit` identifies the class: a
  morphism between identity arrows in the twisted-arrow category is exactly such
  a pair, so the decoding category a universe closed under both formers can be
  interpreted over is at least the diagonal of `Tw(C)`. No theorem here depends
  on an axiom beyond `propext` and `Quot.sound`, and no declaration depends on
  `Classical.choice`.
- `Geb/Prototypes/UniverseVariance/Retract.lean` — the two type formers' action
  when the binder's family moves as well. `Basic` moves the bound object along a
  `GebProto.UniverseVariance.Split` and reads the family through the
  reindexing; here the family over the source is arbitrary, related to the one
  over the target by a `Split` at each index, which is the shape a decoding
  takes once the codes have moved too.
  `GebProto.UniverseVariance.sigmaSplit` and
  `GebProto.UniverseVariance.piSplit` are the two actions, and
  `GebProto.UniverseVariance.sigmaSplit_id`,
  `GebProto.UniverseVariance.sigmaSplit_comp`,
  `GebProto.UniverseVariance.piSplit_id` and
  `GebProto.UniverseVariance.piSplit_comp` their functor laws. So both formers
  carry "the decoding is a retract of the declared one" from the bound object
  and the binder's family to the former's value, and no coherence between the
  two levels is assumed: the section on the bound object is what supplies the
  reindexing the dependent-product former runs backwards.
  `GebProto.UniverseVariance.Split.sect_cast` and
  `GebProto.UniverseVariance.Split.toFun_cast` are the transports the
  composition laws need — a family of `Split`s read at two indices which the
  section identifies only propositionally. No theorem here depends on an axiom
  beyond `propext` and `Quot.sound`, and no declaration depends on
  `Classical.choice`.
- `Geb/Prototypes/UniverseVariance/Universe.lean` — Examples 3.5 and 3.6 of
  [GhaniNordvallForsbergMalatesta2015] over that base.
  `GebProto.UniverseVariance.Fam` is a family of types and
  `GebProto.UniverseVariance.FamHom` a map of codes together with an
  embedding-projection pair between the decodings, the form the chosen section
  takes once the decoding maps are packaged; it composes as a category
  (`GebProto.UniverseVariance.FamHom.id_comp` and its siblings).
  `GebProto.UniverseVariance.univObj` is the universe functor on objects,
  parameterized by a base type and a type former, and
  `GebProto.UniverseVariance.univCodeMap` its action on codes, which reindexes
  the binder's family along the projection — the `replace` of the discrete
  presentation.
  `GebProto.UniverseVariance.sigmaUnivHom` is Example 3.5's morphism map and
  `GebProto.UniverseVariance.piUnivHom` Example 3.6's, the one that does not
  exist over `Set`. `GebProto.UniverseVariance.univCodeMap_id` and
  `GebProto.UniverseVariance.univCodeMap_comp` are the functor laws of the
  action on codes, and `GebProto.UniverseVariance.sigmaUnivHom_id`,
  `GebProto.UniverseVariance.sigmaUnivHom_comp`,
  `GebProto.UniverseVariance.piUnivHom_id` and
  `GebProto.UniverseVariance.piUnivHom_comp` those of the morphism maps
  themselves, decoding components included: each decoding component is
  `Retract`'s action of the corresponding former at the binder's data, so its
  laws are that module's, applied through the extensionality
  `GebProto.UniverseVariance.FamHom.ext`. The device — restricting to the
  subcategory of embeddings so that a mixed-variance functor becomes covariant —
  is Theorem 5.8 of [LindenhoviusMisloveZamdzhiev2021], transported to the
  inductive-recursive setting. No theorem here depends on an axiom beyond
  `propext` and `Quot.sound`, and no declaration depends on `Classical.choice`.
- `Geb/Prototypes/ParanaturalRank.lean` — where strong dinaturality and
  parametricity part. Paranaturality is strong dinaturality
  ([Neumann2023] Definition 2.7), and whether it is parametricity turns on the
  difunctor structure carried at a negative occurrence. At
  `∀ X, ((X → X) → X) → X`, the type [Neumann2023] Section 6.2 names as the
  simplest separating one, `GebProto.ParanaturalRank.ParanaturalHom` is the free
  theorem's hypothesis — `p` and `q` related at every pair of endomorphisms `j`
  intertwines — and `GebProto.ParanaturalRank.TwistedHom` the hypothesis the
  twisted exponential produces, which reaches only the pairs cut out by a
  function backwards.
  `GebProto.ParanaturalRank.twistedHom_of_paranaturalHom` is one containment;
  `GebProto.ParanaturalRank.twistedHom_unitBool` and
  `GebProto.ParanaturalRank.not_paranaturalHom_unitBool` refute the other at
  `Unit` and `Bool`. So the condition the twisted exponential imposes on a
  transformation is the stronger, and
  `GebProto.ParanaturalRank.selfApply` — the term `Λ X. λ p. p (λ x. x)` — is
  what it excludes: `GebProto.ParanaturalRank.selfApply_paranatural` satisfies
  the free theorem at every instance and
  `GebProto.ParanaturalRank.not_selfApply_twisted` fails the twisted condition
  at the separating one. Both hypotheses are transcribed as Section 6.2 states
  them, so what is established is that the two conditions differ, not that they
  are the conditions the two structures produce. No theorem here depends on an
  axiom beyond `propext` and `Quot.sound`, and no declaration depends on
  `Classical.choice`.
- `Geb/Prototypes/ConcreteSyntax.lean` — prototype of the concrete-syntax
  layer for the Geb abstract syntax tree. Every tree type here is a
  `WType`, so its recursion runs through `WType.elim`, `WType.para` or
  a recursor application. `Geb.Ast k` is the initial algebra of
  `F X = Fin k + X × X`, presented as the W-type on `Ast.Shape k`:
  binary trees whose leaves carry a label in `Fin k`. `Ast.ind`
  recovers the two-constructor induction principle, so no proof about
  `Ast` case-splits on `Ast.Shape` or `Ast.Arity` except `Ast.ind`
  itself; outside the proofs, the arity family, its `FinEnum` instance,
  the two constructors and this module's three folds do.
  `Geb.Tree k A` annotates every node with an `A`, and carries
  `extract`/`duplicate` with the three
  comonad laws (`Tree.extract_duplicate`, `Tree.map_extract_duplicate`,
  `Tree.duplicate_duplicate`), the two functor laws (`Tree.map_id`,
  `Tree.map_map`) and the naturality of the two structure maps
  (`Tree.extract_map`, `Tree.duplicate_map`); `duplicate` is
  `WType.para`, redecoration being a paramorphism. `Geb.Doc k` is the
  annotated document type `Tree k Ann`, and `Tree.erase` forgets the
  annotations, with
  `Ast.erase_trivialDoc` the round trip against the trivial
  decoration. `Geb.Rose k` is the rose-tree presentation, and
  `Ast.ofRose_toRose`/`Ast.toRose_ofRose` are the two halves of its
  bijection with `Ast k`, under the convention that reads a rose node as
  a curried function and a fork as application, so that a node's
  children are consumed as a snoclist. `Rose.ofList` builds a node from
  the list of its children, the constructor a parser of variable-arity
  nodes needs, and `Rose.ofList_ofFn` is the transport back to the
  `Fin n`-indexed tuple. `Rose.parseChildren` is the bounded loop
  reading a node's children up to the closing parenthesis, shared by
  every spelling of the rose presentation that closes a child list with
  `')'`.
  `Retraction`, `format_idem` and
  `print_injective` state the law a concrete syntax must satisfy and
  derive formatter idempotence and printer injectivity from it once for
  every syntax. `Geb.Csexp.print`/`Geb.Csexp.parse` are the first such
  syntax, the canonical S-expression encoding of [RFC9804] restricted
  to the bare tree, with `Csexp.parse_print` the retraction and
  `Csexp.format_idem`/`Csexp.print_injective` its two instantiated
  corollaries; the decimal spelling of its lengths, `Geb.Csexp.decOf`, with
  its round trip `Geb.Csexp.digitsVal_decOf`, is in
  `ConcreteSyntax/Decimal.lean`, which the source documents share.
  `finEnumFin` and `finEnumEmpty` name choice-free
  `FinEnum` constructions, mathlib's going through `FinEnum.ofList` and
  depending on `Classical.choice`. No theorem here depends on an axiom
  beyond `propext` and `Quot.sound`, and no declaration depends on
  `Classical.choice`.
- `Geb/Prototypes/CanonicalSExpr.lean` — canonical S-expressions as a data
  type. `Geb.CSexp` is the non-dependent form of the family
  [FormalSExpr] indexes by the octets representing it, and
  `CSexp.render` is that index function: an atom renders as
  `Csexp.printVerbatim`, a list as its elements' renderings between
  parentheses. `Ast.toCSexp` is the map underlying the implemented
  syntax, and `Csexp.print_eq_render_toCSexp` factors `Csexp.print`
  through it — a conformance statement `Csexp.parse_print` does not
  make, since that law says only that the local parser accepts the local
  printer's output. `Rose.toCSexp` is a second map into the family,
  spelling a node as its label applied to its arguments, with
  `Rose.print` its rendering and `Ast.printViaRose` its composite with
  the rose bijection; the two encodings of one tree differ, as
  `GebTests.Prototypes.CanonicalSExpr` exhibits. `Rose.parse` reads the
  second spelling back and `Rose.parse_print` is its retraction, with
  `Rose.format_idem`/`Rose.print_injective` the two instantiated
  corollaries and `Ast.parseViaRose`/`Ast.parseViaRose_printViaRose` the
  same retraction transported across the rose bijection to `Ast k`. What
  distinguishes its parser from the implemented one is that a rose
  node's arity is unbounded: it delegates a node's children to
  `Rose.parseChildren`, which `Geb/Prototypes/ConcreteSyntax.lean`
  supplies, and `Rose.parseAux_print` states its
  measure as the printed length. The module's `## Implementation notes`
  derives the two inequalities that measure has to satisfy and why the
  printed length is taken rather than a node count.
  No theorem here depends on an axiom beyond `propext` and
  `Quot.sound`, and no declaration depends on `Classical.choice`.
- `Geb/Prototypes/ReadableSExpr.lean` — the readable spelling of the rose
  presentation, a whitespace-separated parenthesized text where the
  canonical form is length-prefixed and whitespace-free, so that
  `fork (leaf 0) (fork (leaf 1) (leaf 2))` reads as `(0 (1 2))`. The
  fragment lies inside the [R7RS] `<datum>` grammar; labels are decimal
  numerals, which the [RFC9804] advanced form cannot spell as tokens.
  `Rsexp.print` is the printer, a childless node printing as its bare
  label; `Rsexp.parse` is the parser, built from `Rsexp.parseStep`,
  `Rsexp.parseAux` and the shared `Rose.parseChildren`, with
  `Rsexp.isWs` and `Rsexp.skipWs` the whitespace class and the skip the
  stripping discipline runs. `Rsexp.parse_print` is the retraction,
  `Rsexp.format_idem` and `Rsexp.print_injective` the two instantiated
  corollaries, and `Rsexp.printViaRose`/`Rsexp.parseViaRose` with
  `Rsexp.parseViaRose_printViaRose` the same law transported across the
  rose bijection to `Ast k`. A bare numeral is delimited only by the
  next character not being a digit, so `Rsexp.parseAux_print` carries a
  side condition on the caller's remainder that the canonical
  length-prefixed form does not need. No theorem here depends on an
  axiom beyond `propext` and `Quot.sound`, and no declaration depends on
  `Classical.choice`.
- [CanonicalSExpr/IO.lean](../Geb/Prototypes/CanonicalSExpr/IO.lean) and
  [ReadableSExpr/IO.lean](../Geb/Prototypes/ReadableSExpr/IO.lean) — file
  wrappers using Lean's standard
  [file operations](https://lean-lang.org/doc/api/Init/System/IO.html).
  `Csexp.readFile`/`writeFile` operate on tagged binary trees;
  `Rose.readFile`/`writeFile` on canonical rose expressions;
  `Rsexp.readFile`/`writeFile` on readable rose expressions.
  Rose results compose with `Option.map Ast.ofRose`, and binary trees
  with `Ast.toRose` before writing. `CSexp.writeFile` writes a general
  ASCII expression, rejecting non-ASCII atoms before opening the output.
  Reads return `IO (Option ...)`, separating parser rejection from
  filesystem exceptions. Files are read in full; writes create or
  truncate the destination without adding a newline.
  [ConcreteSyntax/Command.lean](../Geb/Prototypes/ConcreteSyntax/Command.lean)
  provides `lake exe sexpr check FORMAT K INPUT` and
  `lake exe sexpr convert FROM TO K INPUT OUTPUT`. Formats are
  `canonical`, `canonical-rose`, and `readable`; every label must be
  less than `K`. For example,
  `lake exe sexpr convert readable canonical 3 input.sexp output.sexp`
  parses readable input, converts it to `Ast 3`, and writes the tagged
  canonical encoding. Errors produce a nonzero exit status and a
  diagnostic on standard error. Parsing precedes opening the output;
  writes are not atomic. The parsers retain their existing acceptance
  rules, rather than enforcing strict RFC validation.
  [SExprIO tests](../GebTests/Prototypes/SExprIO.lean) exercise file
  round trips, conversions, and error handling under `lake test`.
- `Geb/Prototypes/Definition/` — definitions as terms of the free monad
  of a polynomial signature, designed in [definitions.md](definitions.md).
  `Basic.lean` carries `Direction`, the directions of the free polynomial
  at a shape; derived operations with their expansion `expandOps`;
  linking, evaluation in an algebra with `eval_bind` and `eval_map`;
  recursive equation blocks, their finite unfolding and solutions, and the
  unique M-type solution of a flat guarded block; and an injective encoding
  of terms into rose trees. `Vertex.lean` carries the vertices of a term,
  its subterm at a vertex and the translation of vertices of a subterm, with
  the five directed-container laws of [AhmanChapmanUustalu2014]
  (`subterm_root`, `subterm_append`, `Vertex.append_root`,
  `Vertex.root_append`, `Vertex.append_assoc`), the vertex of each
  direction (`subterm_ofDirection`), and the transport of a body along a
  vertex of its environment (`link_map_append`); its recursion uses the
  executable recursor that `Geb/Cslib/Foundations/Data/PFunctor/Free.lean`
  supplies.
  `Solution.lean` carries the interpretation of derived operations in an
  algebra with the soundness of their expansion (`eval_expandOps`), and
  well-founded blocks, whose bodies refer only to the exports below their
  own, with exactly one solution in every algebra
  (`WFBlock.existsUnique_isSolution`). `Guarded.lean` carries guarded
  blocks, whose bodies are typed as operations over terms of any depth or
  imports, with exactly one solution in the M-type of
  `Geb/Prototypes/MType/` (`GuardedBlock.existsUnique_isSolution`): the
  corecursive solution satisfies the equations (`isSolution_solution`) and
  any two solutions are bisimilar (`eq_of_isSolution`).
  `Presentation/` carries equational presentations whose sides are terms
  of the free monad of any depth, after [KellyPower1993]: a presentation
  (`Presentation`) is a polynomial of equations, whose directions are the
  variables, with two derived operations for the sides. A witness is a term
  of the free monad of the signature summed with the equations (`sum`), and
  its two endpoints (`Presentation.src`, `Presentation.tgt`) are its
  expansions by the handlers sending each equation to one side; the classes
  of terms (`Presentation.Cls`) are the coequalizer of the endpoints. An
  algebra satisfies a presentation exactly when it gives the endpoints of
  every witness equal values (`Presentation.satisfies_iff`), and evaluation
  in it descends to classes (`Presentation.lift`). For finitary
  presentations the classes over `Γ` are the free algebra satisfying the
  equations on `Γ` (`Presentation.existsUnique_lift`), the operations on
  classes respecting classes by `GebProto.eqvGen_of_update`. A system of
  one-step equations of `Geb/Prototypes/QuotientPRA/Signature.lean` is the
  presentation of its sides as terms of depth one
  (`Presentation.ofEquations`), and its classes of closed terms are
  isomorphic, as algebras, to its quotient W-type
  (`Presentation.clsEquiv`). Derived operations present, over the signature
  they extend, the equations stating each new operation to be its body
  (`Presentation.ofDerived`), whose classes are the terms of the base
  signature (`Presentation.clsEquivBase`): every term has the class of its
  unfolding (eliminability) and distinct terms of the base signature keep
  distinct classes (non-creativity), the criteria of [Suppes1957], and the
  models are the algebras of the base signature
  (`Presentation.modelEquiv`). The mirrors under
  `GebTests/Prototypes/Definition/Presentation/` present the free monoid
  on `Γ` by binary trees modulo associativity and the unit laws, whose
  classes are the lists; commutative binary trees, whose classes
  correspond to those of `GebTests/Prototypes/QuotientPRA/CommTree.lean`;
  a definition of depth two, `quad(x) = double(double(x))`; and the
  equation `c = succ(c)`, which neither eliminates `c` nor identifies
  closed terms of zero and successor, and has no solution in the natural
  numbers. `Presentation/Slice/` carries the many-sorted presentations over
  a slice polynomial endofunctor (`Slice.Presentation`): the well-sorted
  terms of the free monad of the underlying polynomial functor
  (`Slice.WellSorted`), preserved by substitution and by the expansion of
  well-sorted derived operations; their evaluation in algebras over the
  sorts (`Slice.evalS`), through the free monad's dependent recursor; the
  classes of each sort, the coequalizer of the endpoints of the well-sorted
  witnesses of that sort (`Slice.Presentation.Cls`); and, for finitary
  presentations, the classes of all sorts as the free algebra over the sorts
  satisfying the equations (`Slice.Presentation.liftAll_g`,
  `Slice.Presentation.eq_liftAll`). Its mirror presents lists with
  concatenation over the sorts of elements and lists, by the recursion
  equations of concatenation. `Presentation/Presheaf/` carries the
  presentations over a presheaf polynomial endofunctor with free arities
  (`Presheaf.Sig`, `Presheaf.Presentation`) as presentations over the slice
  of objects, whose operations include a restriction along each morphism
  (`Presheaf.ops`) and whose equations include the naturality of each
  operation and the identity and composition laws of restriction
  (`Presheaf.REqn`). Their classes form a presheaf
  (`Presheaf.Presentation.clsPsh`), whose functor laws are those equations,
  so the laws of the signature's restriction are not used, and the
  operations commute with restriction (`Presheaf.Presentation.restrCls_op`).
  A quotient presheaf polynomial functor of `Geb/Prototypes/QuotientPRA/`
  with free arities over `I × WalkingParallelPair` is such a presentation
  over `I` (`Presheaf.QPRA.onestep`): its term shapes are the operations
  (`Presheaf.QPRA.termSig`), and each witness shape is an equation between
  its two endpoints, applied to the restrictions of its arguments along the
  reindexing morphisms (`Presheaf.QPRA.endpoint`). For finitary arities,
  term arguments and congruences, the quotient W-type satisfies these
  equations (`Presheaf.QPRA.satisfies_qAlg`), the classes form a model of
  the functor (`Presheaf.QPRA.clsModel`), and the value of classes in the
  quotient and the eliminator of the quotient into the classes are mutually
  inverse at every object (`Presheaf.QPRA.clsEquiv`). Its mirrors restrict
  the class of a point over a natural number, and identify, in the
  presentation of the directions in commutative trees of
  `GebTests/Prototypes/QuotientPRA/Directions.lean`, the two leaf
  directions of the tree of two leaves. No
  theorem here depends on an axiom beyond `propext` and `Quot.sound`, and
  no declaration depends on `Classical.choice`.
- [Triage calculus](../Geb/Prototypes/Computability/Triage.lean)
  represents values with leaf, stem, and fork constructors, and expressions
  as application trees over values. Its tagged binary-tree encoding prevents
  applications beneath value constructors. `decode_encode` and
  `encode_of_decode` prove the decoder's round trips; `recognize_iff` and
  `validBool_of_recognize` identify the recognized subset of binary-tree
  bitstrings. `reduce` distinguishes invalid input, a terminal value, and
  a successor. `reduce_next_sound` proves one contextual contraction;
  `reduce_value_iff` proves that terminal inputs are exactly values.
  `Machine.execute_eq_step` connects an explicit argument-first traversal
  machine to the semantics. Its traversal uses at most `4 * n + 2` abstract
  transitions, and `stateCode_run_length_le` bounds every serialized state
  by `2 * n + 2` bits. The successor itself has at most `2 * n` bits.
  `work_run_bound` derives a quadratic work bound from an explicit
  linear-cost hypothesis for individual transitions. A verified tape
  implementation and end-to-end parser/serializer resource bounds remain
  necessary for a `ComputableInTimeAndSpace` theorem. The implementation
  and its resource model are described in the
  [metalogic design](bitstring-metalogic.md#implemented-valueapplication-representation).
- [Mazzanti's function algebra](../Geb/Prototypes/Computability/Mazzanti.lean)
  implements the numerical syntax of `S(sbs₀, sbs₁)` as an
  arity-indexed polynomial W-type. Constants, projections,
  size-bounded successors, substitution, and simultaneous recursion
  require only syntactic arity checks. The evaluator infers a fixed
  size cutoff, and `Expr.nonSizeIncreasing_eval` proves size soundness.
  `BitTree.eval_checker` identifies an algebra expression with the
  existing tree-and-payload recognizer through a leading-one encoding;
  `BitTree.recognize_resources` transfers the existing machine's
  simultaneous bounds `n + 3` time and `n + 2` space to its singleton
  output. This transfer does not establish a bound for the Lean
  evaluator. The soundness half of Mazzanti's Theorem 5.7, the machine
  characterization, is proved for the bitstring algebra by
  `Geb.SizeBounded.Machine.computableInTimeAndSpace_sem`; completeness
  remains unformalized.
  The development also proves that the empty/singleton convention is
  literally length-nonincreasing exactly when empty input is rejected,
  that the algebra has no internal unrestricted universal evaluator,
  and that the unshared tree-calculus duplication contraction violates
  non-size-increase. See the
  [resource-target discussion](bitstring-metalogic.md#non-size-increasing-function-algebra)
  for the distinction between checking syntax, checking certificates,
  and executing encoded programs.
- [Oitavem's Logs algebra](../Geb/Prototypes/Computability/Oitavem.lean)
  implements [Oitavem2010], Definition 3.1, as a slice polynomial W-type
  indexed by normal and safe arities. Its constructors require only
  syntactic arity checks. The word representation preserves leading zeroes
  and implements the paper's length-lexicographic enumeration.
  `Expr.truncationBound` computes a normal-only bound expression;
  `Expr.truncates_truncationBound` verifies it and `Expr.exists_truncation`
  states Lemma 3.3. `Expr.length_le_poly` proves polynomial output
  length, independently of the safe input's length; `Expr.length_le_pow`
  bounds it by `(m + 2) ^ 2 ^ size` uniformly in the expression, `size`
  its number of nodes, a double exponential attained by iterated squaring.
  `Expr.exists_logarithmic_state` proves that capped safe recursion retains
  the correct numerical state in logarithmically many bits;
  `Expr.exists_logarithmic_prefix` shows that a logarithmic prefix of each
  safe input suffices. `Expr.exists_logarithmic_loop` verifies an indexed
  loop retaining those prefixes directly. `Expr.prefixCutoff` and
  `Expr.recursionCutoff` compute suitable prefix lengths from syntax,
  with logarithmic bounds under polynomial growth of intermediate inputs.
  `Expr.boundedRec` and its
  evaluation equations give the bounded-recursion construction of
  Lemma 3.2. The recursive length
  example and quadratic-output example are executable.
  The machine layer proves reusable physical-input and stored-word
  length and digit readers with workspace and caller-preservation
  contracts, and a loop rule permitting growing output.
  `Machine.computableInTimeAndSpace_squareWord` establishes CSLib's
  `ComputableInTimeAndSpaceOfLength` predicate for the square example
  with a concrete one-work-tape machine, quadratic time, and logarithmic
  space. `Machine.countOutput_runsTo` converts an emitter into a generated-word
  length reader with one additional binary counter;
  `Machine.squareLength_runsTo` applies it to the square example with
  logarithmic space on two work tapes.
  `Machine.computableInTimeAndSpace_length_squareWord` also verifies
  the emitted shortlex result of numerical length after `squareWord`,
  in cubic time and logarithmic space. The theorem for arbitrary
  expressions remains open.
  `Machine.readOutput_runsTo` adds a query countdown and one-bit result
  tape to an emitter, with exact digit, time, and space contracts;
  `Machine.squareDigit_runsTo` applies it to the generated quadratic word.
  [Generated subroutine contracts](../Geb/Prototypes/Computability/Oitavem/Machine/Generated.lean)
  turn emitters with bounded final valuations and parked heads into reusable
  length and digit readers. They initialize their extra scratch tapes and
  inherit the generator's caller-preservation guarantees.
  `Machine.repeatGenerator_emitsIn` repeats a generator with a binary counter
  and fixed tape allocation.
  `Machine.computableInTimeAndSpace_squareWord_squareWord` combines a generated
  length query with that loop to compute the square expression composed with
  itself: quartic output, polynomial time, and logarithmic space on two tapes.
  [Tape allocation](../Geb/Prototypes/Computability/Oitavem/Machine/Allocate.lean)
  places subroutines in larger caller layouts, preserving their time and
  head bounds and leaving protected tapes unchanged at every step.
  [Digit-reader streaming](../Geb/Prototypes/Computability/Oitavem/Machine/Reader.lean)
  emits a virtual word by successive queries, preserving the environment
  through every call. `Machine.squareViaReaderMachine_computes` applies
  this construction to the generated square word on four work tapes.
  `Machine.EmitsIn.computes_polytime_logspace` converts an emitter's
  halting contract with logarithmic head bounds into simultaneous
  polynomial time and logarithmic space, including input-head setup
  and the space bound after halting.
  [Generated constructors](../Geb/Prototypes/Computability/Oitavem/Machine/Compose.lean)
  implement numerical length, string product, and conditional branches;
  finite-state output maps
  implement numerical successor and predecessor, string predecessor,
  and last-digit extraction.
  [Segment generators](../Geb/Prototypes/Computability/Oitavem/Machine/Segment.lean)
  implement iterated predecessor, clamping offsets beyond the source length.
  [Digitwise subtraction](../Geb/Prototypes/Computability/Oitavem/Subtraction.lean)
  proves the signed-carry algorithm correct for the existing shortlex encoding.
  [The subtraction machine](../Geb/Prototypes/Computability/Oitavem/Machine/Subtraction.lean)
  combines virtual length and sentinel-digit readers in two scans, determines
  the sign and significant length, emits the normalized result, and clears its
  seven working ports. Its constructor contract preserves the readers' space
  bound and every caller register outside those ports.
  [Bounded-carry addition](../Geb/Prototypes/Computability/Oitavem/Addition.lean)
  proves the digit algorithm for adding a natural number to an arbitrary
  shortlex word, with every intermediate carry at most the initial carry or one.
  `Expr.transitionOffset` instead derives the required offset from subtraction,
  string product, and other initial functions; `Expr.eval_logTransitionNormal`
  verifies log-transition with the safe value supplied as a normal argument.
  [The generator environment](../Geb/Prototypes/Computability/Oitavem/Machine/Realizer.lean)
  provides fixed private layouts, restoring environment imports, and common
  logarithmic workspace bounds. Its constructors combine independently compiled
  arguments, including repeated references to a caller register.
  A generator carries the initial state and transition function of its
  program, the machine `Turing.MultiTapeTM.ofTr` builds from them; every
  machine of the directory composed from others is likewise built from a
  computable transition composed from its components' transitions, so that
  the tests execute the composed machines through those transitions.
  [Generated reader adapters](../Geb/Prototypes/Computability/Oitavem/Machine/Realizer/Reader.lean)
  return length and digit answers to caller registers and clear their private
  workspace. [Initial-function assembly](../Geb/Prototypes/Computability/Oitavem/Machine/Realizer/Initial.lean)
  covers subtraction, iterated predecessor, and conditional selection;
  `Initial.realize` proves closure under every initial function for polynomially
  bounded generated arguments. `Generator.computes` derives simultaneous
  polynomial time and logarithmic space for closed generators.
  [Prefix capture](../Geb/Prototypes/Computability/Oitavem/Machine/Capture.lean)
  preserves the old saved value throughout a generator call, then replaces
  it with a bounded prefix and clears the capture scratch.
  [Retained-prefix recursion](../Geb/Prototypes/Computability/Oitavem/Machine/Recursion.lean)
  proves an indexed loop with a binary countdown and reusable buffers.
  It also supplies `concatRecGenerator_emitsIn`, which streams indexed
  step digits before the base result without storing the accumulated output.
  `emitPrefix_emitsIn` streams a prefix selected by a binary counter,
  permitting polynomially long output without retaining that prefix.
  [Recursive length over generated input](../Geb/Prototypes/Computability/Oitavem/Machine/RecursiveLength.lean)
  instantiates that loop with `prefixLoop` for `lengthByRec` after `squareWord`.
  The concrete eight-tape machine queries the generated word's digits and
  has simultaneous polynomial time and logarithmic space.
  [Syntax-wide realization](../Geb/Prototypes/Computability/Oitavem/Machine/Realizer/Recursion.lean)
  now proves closure under every constructor. `Expr.realized` substitutes
  polynomially bounded generated arguments over any protected environment.
  Safe recursion retains only logarithmic prefixes and emits its full final
  step; concatenation recursion streams indexed step digits before its base.
  `Expr.computable_polytime_logspace` proves that every fixed unary expression
  has a finite transducer with simultaneous polynomial time and logarithmic
  work space, using identity input and output encodings.
  `Machine.computes_of_space` derives a time bound exponential in the work
  space for any halting transducer, using CSLib's configuration count;
  `Machine.computes_polytime_logspace` is its instance at logarithmic
  space, a simultaneous polynomial time bound, and
  `Machine.computes_expspace` its instance at exponential space, a
  simultaneous doubly exponential time bound. Machine
  completeness is also unformalized. The
  [direct soundness proof](oitavem-logspace-soundness.md) records the
  verified transducer construction and its scope.
  The [presheaf counterexample](../Geb/Prototypes/Computability/Oitavem/PresheafCounterexample.lean)
  shows that finite direction types and a finite index category do not
  suffice for an Oitavem recognizer of hereditary naturality. Over the
  walking arrow, with at most three directions at each shape,
  `nativeCheck_testTree` recovers any Boolean predicate placed in direction
  restriction. The test trees are admissible slice trees, and their
  bitstrings do not depend on the predicate. Diagonalization against the
  spellings of `Geb.BitStream.Oitavem.codedPlain` supplies a total Lean
  predicate for which `no_oitavem_nativeCheck` rules out every unary
  Oitavem expression, directly against the native checker.
  This result leaves recognition under complexity bounds on the signature
  operations open; it uses neither machine soundness nor completeness.
  [Bounded universal quantification](../Geb/Prototypes/Computability/Oitavem/BoundedQuantification.lean)
  supplies `Expr.allSuffixes` and its correctness equation, directly as an
  Oitavem expression with a constant Boolean recursion bound.
  [The Oitavem decision-problem category](../Geb/Prototypes/Typechecker/Oitavem.lean)
  instantiates `Typechecker` using `definableSubmonoid` of unary denotations.
  `Expr.scanProblem` constructs universal position tests, and
  `Expr.presheafScan_pass_iff` transfers a correct local position expression
  to native hereditary naturality. `no_squareFold` separates admissible
  constructor operations from unrestricted W-elimination on explicit trees;
  `no_universal_decider` rules out uniformly running all encoded checkers
  inside the same algebra, even just for their acceptance verdicts.
- [Presheaf local scanning](../Geb/Prototypes/Computability/PresheafScan.lean)
  gives `native_eq_scan` and `positions_eq_native`, reducing the native
  checker to tests at input-node positions. `restrictedEq_eq_true_iff`
  reduces equality with a root-restricted tree to shape equality and
  equality of original subtrees. It imposes no complexity bound on the
  supplied equality operation. See the
  [complexity investigation](presheaf-recognizer-complexity.md) for the
  conditional logspace argument, other resource bounds, related categorical
  results, and the remaining construction of the local word expression.
- [Kristiansen's word algebra](../Geb/Prototypes/Computability/Kristiansen.lean)
  is the constants-and-projections fragment of `SizeBounded`, closed under
  composition and simultaneous recursion on notation, as in
  [Kristiansen2005], § 4. `Geb.Kristiansen.short_or_suffix` proves Lemma 4.5:
  each result is bounded by an expression-dependent constant or is a suffix
  of an input. `exists_reference_bounded` gives a representation of length
  at most that constant plus the arity, the binary size of the input-length
  bound, and two tag bits. `computableInTimeAndSpace_sem` inherits
  polynomial time and linear space from the containing algebra's CSLib
  machine. The logarithmic-size representation does not establish a
  logarithmic-space evaluation machine; that requires a verified compiler
  operating on suffix references. Decision-problem completeness is not
  formalized.
- `Geb/Prototypes/Computability/MultiTape/RunFrom.lean` — the iteration
  equations of a multi-tape machine's run. Cslib defines
  `Turing.MultiTapeTM.runFrom tm cfg t` as the `t`-fold iterate of
  `Turing.MultiTapeTM.step`; `runFrom_zero`, `runFrom_succ_eq_step`,
  `runFrom_succ_eq_step'` and `runFrom_add` state mathlib's `Nat.iterate` laws
  at `runFrom`, `runFrom_comm_of_step` transports a run along a map
  of configurations commuting with two machines' steps, and `runFrom_of_halt`
  fixes a run at a halted configuration. Stated at `runFrom`, they rewrite a
  goal against hypotheses about `runFrom` without unfolding it. The module is
  listed in `GebMeta.classicalAllowedModules` for the reason `OutputString.lean`
  is. Depends on Cslib's
  `Computability.Machines.Turing.MultiTape.Deterministic`.
- `Geb/Prototypes/Computability/MultiTape/OfTr.lean` — the evaluation of a run
  of a machine given by its transition function. Cslib selects a deterministic
  machine's transition `Turing.MultiTapeTM.tr`, and so
  `Turing.MultiTapeTM.step`, by choice from its transition relation, so neither
  reduces. `Turing.MultiTapeTM.stepOfTr tr` is the step the transition function
  `tr` determines; `step_ofTr` and `runFrom_ofTr` identify it, and its iterates,
  with the step and runs of `Turing.MultiTapeTM.ofTr q₀ tr`, so that a test
  evaluates a run of a concrete machine through its transition function. The
  module is listed in `GebMeta.classicalAllowedModules` for the reason
  `OutputString.lean` is. Depends on Cslib's
  `Computability.Machines.Turing.MultiTape.Deterministic`.
- `Geb/Prototypes/Computability/MultiTape/Computes.lean` — the resource bounds a
  halted run of a deterministic machine establishes. Cslib's
  `Turing.MultiTapeTM.ComputesInTimeAndSpace` bounds time and space over every
  computation path of the machine's transition relation; `space_eq_sum`
  states the space of a run as the sum over the work tapes of the cells each
  head visits; `runsInSpace_of_halted`, from
  `visitedByTapeHead_subset_of_halted`, bounds the space of every path by the
  cells a halted run visited, and
  `computesInTimeAndSpace_iff` states that a deterministic machine computes an
  output within time `t` and space `s` exactly when its run of `t` steps has
  halted with that output having visited at most `s` cells;
  `computesInTimeAndSpace_of_halted` is the form for a run halted within the
  bounds. The module is listed in `GebMeta.classicalAllowedModules`: its
  statements mention `Turing.MultiTapeTM.runFrom`. Depends on Cslib's
  `Computability.Machines.Turing.MultiTape.Deterministic`.
- `Geb/Prototypes/Computability/MultiTape/OutputString.lean` — the output a
  multi-tape machine emits along a segment of a run.
  `Turing.MultiTapeTM.outputSymbol tm cfg` is the symbol one step emits, read
  off the transition Cslib selects by choice, so it and `outputString` are
  noncomputable, and `step_output` appends it to the output tape.
  `Turing.MultiTapeTM.outputString tm cfg t` is the concatenation of the symbols
  emitted at each of the first `t` steps from `cfg`, whatever `cfg`'s own output
  tape holds; `outputString_succ`, `outputString_add_eq_append`,
  `outputString_halt` and `outputString_eq_of_halt` compose it along the run,
  and `runFrom_output` and `initCfg_runFrom_output` relate it to the output tape
  Cslib's `Turing.Cfg` carries, `(tm.runFrom cfg t).output = cfg.output ++
  tm.outputString cfg t`. Cslib records a run's output on the configuration
  alone; the machines built here are reasoned about segment by segment, so their
  step lemmas are stated over the segment form. The module is listed in
  `GebMeta.classicalAllowedModules`: its statements mention
  `Turing.MultiTapeTM.runFrom`, which depends on `Classical.choice` through
  Cslib's `Turing.Cfg.inputSymbol`. Depends on
  `Geb.Prototypes.Computability.MultiTape.RunFrom` and Cslib's
  `Computability.Machines.Turing.MultiTape.Deterministic`.
- `Geb/Prototypes/Computability/MultiTape/Rename.lean` — renaming a multi-tape
  machine's alphabet and states along equivalences: `Turing.MultiTapeTM.mapTM`
  on the machine and `Turing.Cfg.mapSym` on its configurations, with
  `step_mapSym`, `runFrom_mapSym`, `outputString_mapSym` and `space_mapSym`
  the commutation lemmas, so that `ComputesInTimeAndSpace.mapTM` and
  `ComputesFunInTimeAndSpace.mapTM` preserve a machine's computations and both
  resource bounds. The renamed machine reads the original's transition, so
  `mapTM` is noncomputable. `computableInTimeAndSpace_of_finite` witnesses
  Cslib's `Turing.MultiTapeTM.ComputableInTimeAndSpace`, whose machines read and
  write `Bool` and carry a state type in `Type`, by a machine over any
  two-symbol alphabet and any finite state type, and
  `computableInTimeAndSpaceOfLength_of_finite` is its form for a function on bit
  strings with bounds in the input length; `listEmb` is the embedding of strings
  an embedding of symbols induces. The module is listed in
  `GebMeta.classicalAllowedModules`: its statements mention
  `Turing.Cfg.inputSymbol`, which depends on `Classical.choice`. Depends on
  `Geb.Prototypes.Computability.MultiTape.Computes`,
  `Geb.Prototypes.Computability.MultiTape.OutputString` and Cslib's
  `Computability.Machines.Turing.MultiTape.Deterministic`.
- `Geb/Prototypes/Computability/TreeScanner/Machine.lean` — a deterministic
  multi-tape Turing machine over Cslib's `Turing.MultiTapeTM` deciding
  `RankedAlphabet.Binary.binRanked.validBool`. `boolEmb` embeds the input
  alphabet into the one-tape machine alphabet `Fin 2`; `stSeek`, `stPlant`,
  `stLive` and `stDead` are the four named states, `transition` is the
  transition function, and `treeScanner` is the machine
  `Turing.MultiTapeTM.ofTr` builds from it. The pending count
  `RankedAlphabet.Binary.depth` tracks is the work head's position: distinct
  markers at cells `0` and `1` separate a count of `0`, of `1`, and of at least
  `2` in a single read, avoiding the restoring substeps a mark-based count would
  need after an overreading subcase. `seekCfg`, `plantCfg` and `sweepCfg` are
  the closed-form configurations of the seek, plant and sweep phases, with their
  field projections stated as lemmas (`seekCfg_state`, `seekCfg_inputPos_val`,
  `seekCfg_workTapePos`, `seekCfg_workTapes`, `plantCfg_state`,
  `plantCfg_inputPos_val`, `plantCfg_workTapePos`, `plantCfg_workTapes`,
  `sweepCfg_state`, `sweepCfg_inputPos_val`, `sweepCfg_workTapePos`,
  `sweepCfg_workTapes`), `sweepCfg`'s state at a live and at a failed scan as
  `sweepCfg_state_live` and `sweepCfg_state_dead`, and `sweepCfg`'s work-symbol
  function in the unapplied form the transition consumes as
  `sweepCfg_workTapeSymbols_eq`. `seekCfg_zero` identifies `seekCfg w 0` with
  `treeScanner.initCfg`, and `validBool_eq_ok_and_depth` restates
  `binRanked.validBool` as the pair of conditions — liveness and a pending count
  of `1` — the machine's emitting step computes. A node bit whose pending count
  underflows below `2` moves the machine to `stDead`, which then walks the input
  head left, ignoring the work tape, matching `RankedAlphabet.scanStep`'s
  absorbing failure. The source module is `Classical.choice`-free; its
  `GebTests/Prototypes/Computability/TreeScanner/Machine.lean` mirror is listed
  in `GebMeta.classicalAllowedModules`, since it reads the machine's output
  through `Turing.Cfg.inputSymbol`, which depends on `Classical.choice` through
  Cslib's `inputSymbolInner`; the mirror evaluates the run of `transition` by
  `Turing.MultiTapeTM.stepOfTr` and transfers the result to `treeScanner` by
  `Turing.MultiTapeTM.runFrom_ofTr`. Depends on Cslib's
  `Computability.Machines.Turing.MultiTape.Deterministic` and
  `Geb.Mathlib.Data.Tree.Ranked.Binary`.
- `Geb/Prototypes/Computability/TreeScanner/Steps.lean` — the machine's
  behaviour under `Turing.MultiTapeTM.step`, `.runFrom` and `.outputString`.
  `step_of_state` restates a step in the form that names `tr`, and
  `treeScanner_tr` identifies the machine's `tr` with `transition`;
  `seekCfg_inputSymbol`, `seekCfg_inputSymbol_end`, `sweepCfg_inputSymbol_succ`
  and `sweepCfg_inputSymbol_zero` are the input symbol at each configuration,
  and `tr_seek_mid`, `tr_seek_exit`, `tr_plant`, `tr_live_leaf`,
  `tr_live_node_deep`, `tr_live_node_shallow`, `tr_live_end_accept`,
  `tr_live_end_reject`, `tr_dead_mid` and `tr_dead_end` resolve `transition`
  across the subcases of state and input symbol, each also discharging the
  matching no-emission fact (`outputSymbol_seekCfg`, `outputSymbol_plantCfg`,
  `outputSymbol_sweepCfg_succ`) through the shared argument the two share.
  `seekCfg_step` and `runFrom_seek` give the seek phase — one step against the
  closed form, and the configuration and output at every step up to the input's
  length; `seekCfg_exit` and `plantCfg_step` are the two phase boundaries;
  `sweepCfg_step` and `runFrom_sweep` give the sweep phase in the same shape,
  one machine step per bit rather than a sequence of finer-grained substeps.
  `sweepCfg_zero_halts` and `outputSymbol_sweepCfg_zero` are the emitting step
  at the input's left end, and `halts_at` and `outputString_eq` compose the
  three phases into the halting step count and the emitted output. The source
  module is listed in `GebMeta.classicalAllowedModules`: its statements read the
  input through `Turing.Cfg.inputSymbol`, which depends on `Classical.choice`
  through Cslib's `inputSymbolInner`. Depends on
  `Geb.Prototypes.Computability.TreeScanner.Machine` and Cslib's
  `Computability.Machines.Turing.MultiTape.Deterministic`.
- `Geb/Prototypes/Computability/TreeScanner/Bound.lean` —
  `computableInTimeAndSpace_validBool`: `treeScanner` is
  `Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength` at `fun w : List Bool ↦
  [binRanked.validBool w]` with the identity encodings, time bound `fun n ↦ 2 *
  n + 3` and space bound `fun n ↦ 2 * n + 4`, through
  `Turing.MultiTapeTM.computableInTimeAndSpaceOfLength_of_finite`, since the
  machine's alphabet is `Fin 2` where Cslib's predicate reads `Bool`. The time
  bound is the sum of the seek, plant and sweep phase lengths from `Steps.lean`;
  the space bound follows since each step visits at most one new work cell. The
  source module is listed in `GebMeta.classicalAllowedModules`: its space
  conjunct rests on `Turing.MultiTapeNTM.RunPath.space`, a `Finset.image` through
  `Turing.MultiTapeNTM.RunPath.visitedByTapeHead`, and mathlib's `Finset.image`
  depends on `Classical.choice`. Depends on
  `Geb.Prototypes.Computability.TreeScanner.Steps` and Cslib's
  `Computability.Machines.Turing.MultiTape.Deterministic`.
- `Geb/Prototypes/Computability/BitTree/Encoding.lean` — the W-type of
  `X ↦ List Bool + X × X`, with leaf and fork constructors and a direct
  bit encoding. Forks use `1`; leaves start with `0`, escape each payload
  bit `b` as `1b`, and end with `0`. `validBool_iff_existsUnique`
  characterizes accepted words as encodings of exactly one tree.
  `length_encode_forks` gives `3 * I + 2 + 2 * B` bits for `I` forks
  and `B` payload bits. `Scanner.lean` implements the unified left-to-right
  scan, distinguishing structural tags from payload bits in finite control.
  `Examples.lean` checks empty leaves, payloads, incomplete encodings and
  trailing trees.
- `Geb/Prototypes/Computability/BitTree/Bound.lean` —
  `Geb.BitTree.computableInTimeAndSpace_validBool` proves the unified
  recognizer takes at most `n + 3` transitions and `n + 2` visited work
  cells on inputs of length `n`, as
  `Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength` with the identity
  encodings, through
  `Turing.MultiTapeTM.computableInTimeAndSpaceOfLength_of_finite` since
  the alphabet is `Fin 2`. `Machine.lean` supplies a machine with
  one work tape and seven states; `Steps.lean` simulates every input prefix.
  The input head reads each bit once after two initialization transitions.
  The work head represents the pending-subtree count, with one marker
  detecting completion of the last leaf. The space theorem bounds the
  visited positions directly, including blank cells.
- `Geb/Prototypes/Computability/BitTree/BinaryMachine/Bound.lean` —
  `Geb.BitTree.BinaryMachine.computableInTimeAndSpace_validBool` proves
  the same recognition function computed simultaneously in `6 * n + 5`
  steps and `3 * ((n + 2).size + 1)` visited work cells. The statement is the machine-specific
  `Turing.MultiTapeTM.ComputesFunInTimeAndSpace` with the bit strings
  embedded by `listEmb boolEmb`, since Cslib's
  `Turing.MultiTapeTM.ComputableInTimeAndSpace` quantifies over machines
  reading and writing `Bool` and this machine's alphabet is `Fin 4`; a
  binary re-encoding of the work alphabet is the step from one to the
  other. The input head
  consumes each bit once and stays stationary during counter updates.
  Two work tapes hold the monotonically increasing counts of forks plus
  one and completed leaves; a third head counts unequal digit positions.
  `Counter.lean` proves the binary-increment potential identity;
  `Accounting.lean` sums the resulting costs over the scanner's transitions.
  `Carry.lean`, `Return.lean`, `Macro.lean` and `BitStep.lean` establish
  the actual machine transitions and intermediate head bounds;
  `Execution.lean` composes them over every input prefix. The execution
  and resource correspondence modules are listed in
  `GebMeta.classicalAllowedModules` because CSLib's execution and
  visited-cell APIs use `Classical.choice`. The tree encoding, scanner,
  counter arithmetic and accounting proofs are constructive.
- `Geb/Prototypes/Computability/BitTree/Elias/Code.lean` — Elias delta
  coding of `n + 1`, allowing zero-length payloads. `readNat` identifies
  one canonical prefix and retains the unconsumed suffix. Roundtrip and
  prefix uniqueness are constructive. `length_encodeNat` gives the exact
  header length `(n + 1).size + 2 * ((n + 1).size.size - 1)`, bounded by
  `3 * (n + 1).size`. `CodeBits.lean` supplies canonical positive binary
  words and fixed-width reads. The construction follows [Elias1975].
- `Geb/Prototypes/Computability/BitTree/Elias/Tree.lean` — the same
  bitstring-labeled full binary trees with one tag per node and raw
  payloads preceded by delta-coded lengths. `length_encode` separates
  the `2 * I + 1` shape bits, `B` raw payload bits and the sum of the
  delta headers over leaves. The length overhead is logarithmic per
  leaf; it need not be sublinear in the whole tree's size when there
  are many short payloads. `readTree` parses a tree prefix with explicit
  fuel; `decode` requires complete input consumption, and
  `validBool_iff_existsUnique` characterizes acceptance. `CodeExamples.lean`
  checks binary-size boundaries, empty payloads and trailing input.
- `Geb/Prototypes/Computability/BitTree/Elias/RepresentationSize.lean` —
  representation size, independently of recognizer work space. For every
  positive `k`, average payload length at least `36 * k ^ 2 + 10 * k + 1`
  ensures `k * (encode t).length ≤ (k + 1) * B`, where `B` is total
  payload length. `representation_redundancy_vanishes` gives the
  quantified `B + o(B)` limit for arbitrary families with diverging
  average payload length, uniformly in node count and shape.
  `RepresentationLowerBound.lean` counts fixed-length bitstrings and
  embeds them in fixed-fork-count trees, proving that every lossless
  binary code needs at least `B` bits in the worst case.
  `length_encode_le_competitor` combines these bounds to compare with
  any lossless code's worst-case bound on the same fork/payload-size
  class. The asymptotic claim requires growing average payload length;
  it supplies no random-access or navigation index. [Navarro2016]
  supplies the multivariable little-o context.
- `Geb/Prototypes/Computability/BitTree/Elias/Bound.lean` —
  `Geb.BitTree.Elias.Machine.computableInTimeAndSpace_validBool` proves
  the delta-length recognizer uses at most `5 * n ^ 2 + 16 * n + 2`
  transitions and `4 * (n + 2)` visited work cells. The statement is the machine-specific
  `Turing.MultiTapeTM.ComputesFunInTimeAndSpace` with the bit strings
  embedded by `listEmb boolEmb`, since Cslib's
  `Turing.MultiTapeTM.ComputableInTimeAndSpace` quantifies over machines
  reading and writing `Bool` and this machine's alphabet is `Fin 3`; a
  binary re-encoding of the work alphabet is the step from one to the
  other. The input head
  consumes each bit once. Four work tapes hold a pending-subtree count,
  the initial zero-prefix count, and two binary fields. Countdown
  routines scan the full stored width; the quadratic bound includes
  malformed inputs with length fields exceeding the remaining input.
  `ScannerCorrect.lean` equates the streaming scanner with the decoder;
  `MachineAccounting.lean` bounds field widths and transition costs.
  The machine execution and resource proofs are listed in
  `GebMeta.classicalAllowedModules` because CSLib's execution and
  visited-cell APIs use `Classical.choice`. The encoding, scalar
  scanner, finite-word operations and accounting remain constructive.
- `Geb/Prototypes/Computability/BitTreeScanner/Encoding.lean` — binary trees
  with bitstrings at the leaves as Cslib's `PFunctor.FreeM` at the polynomial
  functor `square : X ↦ X × X` and the type `List Bool`, named `Geb.BitTreeScanner.BitTree`,
  with `leaf` and `pair` as its two forms, and their prefix encoding `spell`:
  a pair is `true` followed by its children's spellings, a leaf `false`
  followed by `leafBody`, the Elias gamma code [Elias1975] `gamma` of the
  bitstring's length plus one and then the bitstring. The gamma code of
  `N ≥ 1` is `⌊log₂ N⌋` zeros then the digits of `N` from the most
  significant, stated through mathlib's `Nat.bits`; `ofBits` is the value
  of a digit list least significant first, `ofBits_bits` and `bits_ofBits`
  the round trip on the lists ending in a one, `exists_bits_eq_append_true`
  that a positive number's digits are such a list, `gamma_ofBits` the code
  of such a list's value in the form a reader recovers, and `length_gamma`
  its length, twice the number of digits less one; `bits_length_le_iff`,
  `lt_two_pow_bits_length` and `bits_length_mono` relate the digit count to
  the powers of two. The bits at which the spelling branches are those of
  the recursive two-bit-per-node scheme [Jacobson1989] § 1 states for
  unlabelled binary trees, with each leaf's payload in place after its bit;
  `pairs`, `payload` and `gammaLength` count a tree's pairs, payload bits
  and length-code bits, and `length_spell` shows a tree of `p` pairs and
  `m` payload bits spelled by `2 * p + 1 + m` bits plus its leaves' gamma
  codes, with `length_leafBody` the leaf's share. `spell` and the three
  counts are `PFunctor.FreeM.liftM` into the continuation monad `Cont`,
  since the code generator does not compile `PFunctor.FreeM.rec` and a
  self-recursive definition is barred; the equations `spell_pure`,
  `spell_liftBind`, `spell_leaf` and `spell_pair` hold by `rfl`. Depends on
  Cslib's `Foundations.Data.PFunctor.Free` and mathlib's
  `Control.Monad.Cont` and `Data.Nat.Bits`.
- `Geb/Prototypes/Computability/BitTreeScanner/Scan.lean` — the left-to-right
  scan accepting exactly the spellings, run at a bound on a gamma code's
  zeros. `Mode` is the scan's mode — expecting a tree, reading a leaf's
  gamma-code zeros, its digits or its payload, completed, or failed — and
  `Scan` carries a mode, the count of trees pending beyond the one in
  progress, which is `RankedAlphabet.Binary.depth` less one so that
  completion is a mode rather than a count, the width of the leaf's digit
  cells, and its digits least significant first, the length as read and
  then the payload remaining. `decList` is the decrement of a digit list, a
  `List.foldr` into a function of whether the borrow has been absorbed
  since the code generator does not compile `List.rec`, with
  `ofBits_decList` lowering the value by one and `allFalse_iff` the zero
  test; `settleCount` closes the leaf when no payload remains and
  `settleDigits` starts the countdown when the digits fill the width;
  `close` is the state a completed tree leaves, `scanStep` the step at a
  bound, failing at a zero beyond it, `scanFrom` its `List.foldl`, `bound`
  a word's length's digit count, `scanAt` the scan from `init` at a bound,
  `scanFinal` the scan at the word's own bound, and `validBool` and `Valid`
  what it accepts, one condition: the final mode is the completed one. The
  bound is what keeps a reader's digit cells logarithmic on every input.
  `scanFrom_replicate_false`, `scanFrom_bits`, `scanFrom_settleCount`,
  `scanFrom_true_reverse` and `scanFrom_leafBody` are soundness phase by
  phase, and `scanFrom_spell` a spelling shorter than the bound's power of
  two scanned from the expecting mode completing its pending count, giving
  `valid_spell`; `exists_of_settleCount`, `exists_of_settleDigits`,
  `exists_of_zeros` and `exists_spell_append_of_length_le` are
  completeness, the last recursing on a bound on the word's length since
  the pair case applies its hypothesis to the remainder the left child
  leaves, giving `exists_spell_of_valid` and `valid_iff_exists_spell`;
  `eq_nil_of_spell_eq_spell_append` shows no spelling a proper prefix of
  another, so the encoding is a prefix code. `scanAt_take_succ` is the
  scan of a prefix extended by one bit, the form a machine step consumes.
  Depends on `Geb.Prototypes.Computability.BitTreeScanner.Encoding`.
- `Geb/Prototypes/Computability/BitTreeScanner/Counter.lean` — the redundant
  binary counter of [Okasaki1998] Chapter 9 for the pending count, digits
  `Redundant.Digit` zero to two least significant first, with `value` the
  number denoted, `inc` turning a run of twos into ones and raising the
  digit above, `dec` turning a run of zeros into ones and lowering the
  digit above, erasing a top digit that would become zero, and `nlz` the
  canonical form without leading zero; `value_inc` and `value_dec` change
  the value by one, `nlz_inc` and `nlz_dec` preserve the form,
  `value_eq_zero_iff` makes the zero test one read, and
  `length_le_bits_length` bounds the digits by the value's. `carryLength`,
  `borrowLength` and `nonOnes` are the chain lengths and the potential,
  with `nonOnes_inc_add_carryLength_le` and
  `nonOnes_dec_add_borrowLength_le` the amortisation: a chain turns as many
  digits into ones as it passes. `closes`, `treeStep`, `runTree` and
  `treeAt` replay the pending count in the counter alongside the scan, a
  pair bit incrementing and a leaf's close decrementing, and `GoodTree`,
  `scanStep_eq_close_of_closes`, `goodTree_treeStep` and `goodTree_treeAt`
  show the replay denotes the scan's count. Depends on
  `Geb.Prototypes.Computability.BitTreeScanner.Scan`.
- `Geb/Prototypes/Computability/BitTreeScanner/Cost.lean` — the cost model
  of the two-pass machine and its amortised bound. `Good` is the invariant
  of the states the scan reaches at a bound, `good_scanAt` its
  preservation, `count_le_length` and `length_treeAt_le` the pending
  count's bound by the prefix's length and the counter's digits by the
  bound; `incCost` and `decCost` are the steps a chain of the pending
  count's counter takes, `chainCost` and `failCost` a chain of the leaf's
  count and the failed decrement that closes a leaf, `pendingCount` and
  `pendingDigits` the work a payload bit and a length digit carry before
  the next bit, `cost` the steps a bit costs and `endCost` the steps from
  the input's end to the halt, `time` their sum over a word; `potential`
  weights the leaf's zero digits and width and the pending count's digits
  that are not one, `cost_add_potential_le` bounds a bit's cost against it
  by nine, and `time_add_endCost_le` gives `9 * n + 1` for the scan of `n`
  bits. `incB` and `carryLengthB` are the ordinary binary increment and its
  carry, `bits_succ` identifying the increment with `Nat.bits` of the
  successor, `seekIncCost` and `seekTime` the counting pass's steps, and
  `seekTime_le` its bound `4 * n` by the potential `count_true_incB_add_carryLengthB_le`
  accounts. `borrowLength` and the `getD_decList_*` equations describe the
  leaf count's decrement cell by cell, as the `getD_incB_*` equations do
  the ordinary increment's. `settleTree` and `settleTreeDigits` are the
  counter after the work a payload bit and a length digit carry, with
  `treeStep_zeros_true`, `treeStep_bits` and `treeStep_count` identifying
  them with the replay's step; `totalTime` is the machine's steps to the
  halt, the counting pass's, the return's and the scan's, and
  `totalTime_le` its bound `14 * n + 4`. Depends on
  `Geb.Prototypes.Computability.BitTreeScanner.Counter`.
- `Geb/Prototypes/Computability/BitTreeScanner/Machine.lean` — the two-pass
  three-tape machine `bitTreeScanner` over the alphabet `Fin 4` and the states
  `stInit` through `stDead`, built by `Turing.MultiTapeTM.ofTr` from its
  transition function `transition`: the first pass counts the input's length in
  binary on the ruler tape, the second runs `scanStep` at the bound the count
  gives, the pending count as a redundant counter on the first tape, a leaf's
  length on the second, and the ruler's digits bounding a gamma code's zeros,
  its head moving up one cell per zero and finding blank exactly when the code
  exceeds the bound. `tapeDigits`, `tapeCount`, `tapeLeaf`, `headLeaf`,
  `headRuler` and `stateOf` read the tapes, heads and state off a scan state and
  a counter, `seekCfg` and `backCfg` are the closed forms of the counting pass
  and the return over the input, `cfgAt` the closed form of the scan at a scan
  state and a counter after a prefix, and `cfgOf` that at the scan's state and
  counter after the prefix, read off `scanAt` and `treeAt`. Depends on
  `Geb.Prototypes.Computability.BitTreeScanner.Cost` and Cslib's
  `Computability.Machines.Turing.MultiTape.Deterministic`.
- `Geb/Prototypes/Computability/BitTreeScanner/Tapes.lean` — the tapes at the
  closed forms, cell by cell: `tapeBase`, `tapeLeaf_blank`,
  `tapeLeaf_zeros_zero`, `tapeLeaf_dead`, `tapeLeaf_zeros_succ` and
  `tapeLeaf_bits_full` the leaf tape at each phase, `tapeDigits_incB` the
  ruler tape after an increment, `tapeDigits_decList` the leaf tape after a
  decrement, and `tapeCount_inc` and `tapeCount_dec` the count tape after a
  chain of the pending count, each the equation a chain's absorbing step
  writes; `raise` is the symbol a carry writes at the digit absorbing it.
  Held to the standard axiom set: cells are located by cases on the atomic
  inequalities bounding them, since `omega` closing a conjunction or reading
  a negated one depends on `Classical.choice`, and a digit above a list's
  end is read through `getD_of_length_le` in place of mathlib's
  `List.getD_eq_default`. Depends on
  `Geb.Prototypes.Computability.BitTreeScanner.Cost` and
  `Geb.Prototypes.Computability.BitTreeScanner.Machine`.
- `Geb/Prototypes/Computability/BitTreeScanner/Steps.lean` — index of the
  modules composing the machine's steps into runs. `Steps/Cfg.lean`, held to the
  standard axiom set, has `next`, the configuration a step lands on given the
  transition's actions, `headBound` and `HeadsLE` bounding every head by three
  cells above the word's bound, the closed forms of every chain (`seekCarryCfg`,
  `incCarryCfg`, `decBorrowCfg`, `borrowCfg`, `clearCfg` and their companions)
  with the `headsLE_*` lemmas keeping each within the bound, and `cfgAt_count`,
  `clearCfg_zero` and `mainCfg_eq_cfgAt` identifying the closed forms a chain
  begins or ends at with the scan's. The remaining modules but
  `Steps/Transition.lean` are admitted to `GebMeta.classicalAllowedModules`,
  since their statements read the input through `Turing.Cfg.inputSymbol`.
  `Steps/Basic.lean` has `bitTreeScanner_tr`, identifying the machine's `tr`
  with `transition`, the step at each shape of transition and `Run`, a number of
  steps between two configurations emitting nothing with the heads within the
  bound throughout, composed by `run_step`, `run_seq`, `run_family` and
  `run_family_down`; `Steps/Transition.lean` resolves `transition` at each case
  of its table, by `rfl`; `Steps/Seek.lean` runs the counting pass,
  `run_seekInc` one bit's increment in `seekIncCost` steps and `run_first` from
  the initial configuration to the scan's start; `Steps/Count.lean` runs the
  pending count's chains, `run_inc` a pair bit's increment in `incCost` steps
  and `run_close` a leaf's closing decrement in `decCost` steps;
  `Steps/Leaf.lean` runs the leaf count's chains, `run_decrement`, `run_fail`,
  `run_pendingCount` and `run_pendingDigits`; `Steps/Bit.lean` gives
  `run_cfgAt_step`, a bit at any state satisfying the invariants in `cost` steps
  to the closed form at the scan's next state; and `Steps/Run.lean` composes the
  whole computation, `halts_at`, `outputString_eq` and `headsLE_runFrom` the
  halt after `totalTime` steps, the emitted decision and the heads within the
  bound throughout. Depends on
  `Geb.Prototypes.Computability.BitTreeScanner.Machine` and
  `Geb.Prototypes.Computability.TreeScanner.Steps`.
- `Geb/Prototypes/Computability/BitTreeScanner/Bound.lean` —
  `computableInTimeAndSpace_validBool`: `bitTreeScanner` computes
  `validBool`, singleton-listed, in `14 * n + 4` steps and
  `3 * (n.bits.length + 4)` cells, logarithmic space. The statement is the machine-specific
  `Turing.MultiTapeTM.ComputesFunInTimeAndSpace` with the bit strings
  embedded by `listEmb boolEmb`, since Cslib's
  `Turing.MultiTapeTM.ComputableInTimeAndSpace` quantifies over machines
  reading and writing `Bool` and this machine's alphabet is `Fin 4`; a
  binary re-encoding of the work alphabet is the step from one to the
  other. The time is
  `totalTime_le`, and `space_le` counts the cells each head visits as
  at most those from `0` to `headBound`. The module is listed in
  `GebMeta.classicalAllowedModules`: the space conjunct rests on
  `Turing.MultiTapeNTM.RunPath.space`, a `Finset.image` through
  `Turing.MultiTapeNTM.RunPath.visitedByTapeHead`, and mathlib's `Finset.image`
  depends on `Classical.choice`. Depends on
  `Geb.Prototypes.Computability.BitTreeScanner.Steps` and mathlib's
  `Data.Int.Interval`.
- `Geb/Prototypes/Computability/BitTree/EliasBinary/Bound.lean` —
  `Geb.BitTree.EliasBinary.computableInTimeAndSpace_validBool` proves
  that the same Elias-length tree language is recognized in at most
  `25 * n + 6` transitions and `9 * ((2 * n + 2).size + 3)` visited work
  cells, so the size bound of `Elias/RepresentationSize.lean` is met by
  a linear-time, logarithmic-space recognizer. The statement is the machine-specific
  `Turing.MultiTapeTM.ComputesFunInTimeAndSpace` with the bit strings
  embedded by `listEmb boolEmb`, since Cslib's
  `Turing.MultiTapeTM.ComputableInTimeAndSpace` quantifies over machines
  reading and writing `Bool` and this machine's alphabet is `Fin 4`; a
  binary re-encoding of the work alphabet is the step from one to the
  other. The machine reads the
  input twice: `PassOne.lean` counts its length into binary counters
  whose width serves as a ruler for zero runs and length fields, and
  the second pass consumes each bit in constant amortized time.
  `Machine.lean` holds the transition table over nine work tapes, three
  pairs of a register with a monotone binary counter and a mismatch
  marker (`Layout.lean`), the length pair mirrored so that its most
  significant bit is read first. `Account.lean` and `Cost.lean` give
  the streaming scanner's abstract state and a potential function
  under which each bit costs a constant; `Need.lean` shows a scan
  cannot accept before the input is as long as the counters demand,
  which justifies capping the fields at the ruler. `Increment.lean`,
  `Represent.lean` and `Steps.lean` establish the counter routine, the
  tape invariants and the single transitions; `Simple.lean`,
  `Zeros.lean`, `SizeRead.lean`, `LengthRead.lean` and `Payload.lean`
  realize one bit in each scanner phase; `BitStep.lean` and
  `Execution.lean` compose them over every input prefix. The modules
  stating facts about CSLib executions are listed in
  `GebMeta.classicalAllowedModules`; the scanner accounting, the cost
  potential and the counter arithmetic are constructive.
- `Geb/Mathlib/Computability/Cobham/Basic.lean` — a Cobham-style function
  algebra on bitstrings, recursing by bounded recursion on notation
  [Cobham1965]: its arity relation `sig` as a `SlicePFunctor` over `ℕ`,
  its syntax `sig`'s slice W-type, and its semantics `eval` by the
  W-type's eliminator. Adds a `concat` generator beyond
  [HeraudNowak2011]'s grammar, grounded in [Strahm2003]'s operator list
  `[ε, I, s₀, s₁, ∗; COMP, BRN]`. Cobham's class `C` restricts to the
  trees whose `boundedRec` nodes respect the length bound
  `RecBoundedValue` states, with `C.eval` the meaning at an expression's
  own arity; `concatOf`/`smashOf` are the two generators as expressions
  of arity two. `pred` and `cond` are the derived predecessor and
  four-way conditional, transcribing [HeraudNowak2011] § 4's `Rec` terms
  with a concatenation bound in place of its smash bound. `SmashFree`
  names the subalgebra `[ε, I, s₀, s₁, ∗; COMP, BRN]`, which
  [Strahm2003] Theorem 1(2) contains in the functions computable
  simultaneously in polynomial time and linear space [Thompson1972].
  Depends on `Geb.Mathlib.Data.FinEnum`,
  `Geb.Mathlib.Data.PFunctor.Slice.W`,
  `Geb.Mathlib.Data.PFunctor.Slice.Decidable` and
  `Geb.Mathlib.Data.PFunctor.Univariate.Finitary`. `sigFinitary` resolves
  through `FinEnum.unit`, `FinEnum.finFin` and `FinEnum.finSum` under
  `open scoped FinEnum`. `transport_transport` gives transport along a
  composite equality as the composition of two transports.
  Also `semAt`, the meaning of a tree at a given arity, named once rather than
  spelled at each site; the empty bitstring at an arbitrary arity `zeroAt`;
  and the combinators branches are built from — `prepend` prepending a fixed
  word to an expression and `constAt` the constant word at a given arity,
  `predIter` the iterated predecessor, and `diag` a binary expression at its
  sole argument in both positions.
  `Classical.choice`-free.
- `Geb/Mathlib/Computability/Cobham/Scan.lean` — the scan combinator: a
  right-to-left fold over a bitstring whose state is a bitstring, as a
  `boundedRec` node of `C`. `scanRaw` assembles the node from a base, two
  steps of arity one lifted into `evalRec`'s step shape by `liftRaw`, and
  the bound child `boundRaw` prepending `growth` bits; `wValid_scanRaw`
  gives its admissibility from its components' own together with their
  index equations. `scanSem` is the meaning read at the raw tree, before
  any recursion bound exists, and `scanSem_eq` identifies it with
  `List.foldr` of `scanStepWord` from `baseWord`. `scan` takes a length
  bound on that meaning and produces the member of `C`, with
  `scanSem_eq_eval` reading the meaning back through `C.eval`. Depends on
  `Geb.Mathlib.Computability.Cobham.Basic`. `Classical.choice`-free.
- `Geb/Mathlib/Computability/Cobham/Tree.lean` — a recognizer for the
  preorder spellings of `binRanked`'s terms, as an expression of `C`.
  `comb` is `Cobham.scan` at `combFalseStep` and `combTrueStep`, the
  leaf and node steps of the fold, carrying the stack depth and the
  underflow verdict in one value: the depth in unary offset by one
  while no node bit has been read below depth two, and the absorbing
  `[false]` once one has; `eqOne` tests a bitstring for length one;
  `isTree` composes `eqOne` with the scan's predecessor, carrying no
  `boundedRec` node of its own. `combSem_eq` identifies the scan with
  `RankedAlphabet.Binary.depth` and `RankedAlphabet.Binary.ok`;
  `eqOneSem_eq` identifies the one-test with a length test;
  `isTreeSem_eq_ite` pins the recognizer's value on both branches;
  `isTreeSem_eq_singleton_iff_valid` identifies the recognizer with
  `binRanked.Valid`, and `isTreeSem_eq_singleton_iff_exists_spell`
  composes that with `RankedAlphabet.valid_iff_exists_spell` to give
  acceptance of exactly the spellings of `binRanked`'s terms.
  `isTree_smashFree` places the recognizer in the subalgebra
  `SmashFree` names; with [Strahm2003] Theorem 1(2), deciding
  `binRanked.Valid` is computable simultaneously in polynomial time and
  linear space. Depends on `Geb.Mathlib.Computability.Cobham.Basic`,
  `Geb.Mathlib.Computability.Cobham.Scan` and
  `Geb.Mathlib.Data.Tree.Ranked.Binary`. `Classical.choice`-free.
- `Geb/Mathlib/Computability/Cobham/Cases.lean` — definition by cases: a
  combinator selecting among `2 ^ p` expressions of arity one by the low `p`
  bits of a scrutinee, and applying the selected one to a second argument.
  `casesRaw` is built by recursion on the number of bits dispatched on, each
  level a `cond` node whose scrutinee is argument zero and whose branches
  shift that argument into the recursive subtree; `wValid_casesRaw` gives
  admissibility from the branches' own, and `recBounded_casesW` the recursion
  bound from the branches' own together with what `cond` and `pred` already
  carry, so the combinator imposes no further condition on what it selects
  among. `casesSem_eq` identifies the meaning with the branch the scrutinee
  selects.
  Also the words the combinators of `Cobham/Basic.lean` contribute:
  `stepWord_predIterOf`, `stepWord_prependOf`, `baseWord_prependOf`,
  `baseWord_constAtOf`, `stepWord_constAtOf` and `stepWord_diagOf`. Depends on
  `Geb.Mathlib.Computability.Cobham.Basic` and
  `Geb.Mathlib.Computability.Cobham.Scan`. `Classical.choice`-free.
- `Geb/Mathlib/Computability/Cobham/RankedTree.lean` — the validity scan of
  `Geb/Mathlib/Data/Tree/Ranked/Preorder.lean`, at an arbitrary ranked alphabet,
  composed with a verdict test into a recognizer, as an expression of `C`.
  `stateWord` lays the scan state out as a bitstring — the liveness flag, the
  incomplete block in a slot of the alphabet's width delimited by `bufBits`'s
  sentinel and padding, then the pending count in unary — and `decodeState`
  inverts a bounded prefix of it back to a `Scan`, up to capping the pending
  count at the depth window `R.maxArity + 1`, through `List.ofFn` rather than
  `Fin` arithmetic so the module needs no `Fintype`-derived decidability.
  `rankedStep` dispatches on that prefix with `casesOf`, rewriting a bounded
  prefix (`nextPrefix`) and dropping a bounded number of bits (`dropCount`) per
  step; `rankedSem`, `ranked` and `rankedOf` carry the recursion with
  `Cobham.scan`, its bound discharged by `length_rankedSem_le`. `acceptWord` is
  the accepting state's word and `acceptTest` the test separating it from every
  other state the scan reaches; `isRankedRaw`, `isRanked`, `isRankedOf` and
  `isRankedSem` compose that test onto the scan. `stateWord_scanStep_of_lt` and
  `stepWord_rankedStep_of_lt` connect a step of the expression to a step of
  `RankedAlphabet.scanStep`, and `rankedSem_eq` extends that to
  `RankedAlphabet.scanFinal` on the whole word. `isRankedSem_eq_ite` pins the
  recognizer's value on both branches; `isRankedSem_eq_singleton_iff_valid`
  identifies it with `RankedAlphabet.Valid`, and
  `isRankedSem_binRanked_eq_singleton_iff_isTreeSem` specialises the alphabet to
  `RankedAlphabet.Binary.binRanked` to identify the language it accepts with
  the language `Cobham.isTree` accepts. Neither `SmashFree (ranked R)` nor
  `SmashFree (isRanked R)` is stated; `Cobham/Tree.lean` keeps the subject of
  `isTree_smashFree` and the
  [Strahm2003] Theorem 1(2) reasoning. Depends on
  `Geb.Mathlib.Computability.Cobham.Tree` and
  `Geb.Mathlib.Data.Tree.Ranked.Binary`. `Classical.choice`-free.
- `Geb/Mathlib/Computability/Cobham/Fold.lean` — the catamorphism of a list of
  bits at a carrier admitting a `p`-bit encoding, as an expression of Cobham's
  class. `foldStep` is the case combinator at the `p` bits of the state, its
  branches the constant words spelling the carrier-level step's result, and
  the diagonal supplies the state in both the scrutinee and the argument
  position; `foldSem` is the scan's meaning at that step and at the encoded
  initial value, and `fold` carries the recursion with `Cobham.scan`, its
  bound discharged by `length_foldSem_le`. `foldSem_eq` identifies the value
  with `List.ofFn` of the encoding of `w.foldr step init`, under the
  retraction hypothesis `∀ a, dec (enc a) = a`; `length_foldSem` does not take
  that hypothesis, every state the scan produces being a `List.ofFn` of an
  `enc` value whatever `dec` does off the image of `enc`. The carrier is
  arbitrary and carries no `Fintype` or `FinEnum` instance; its finiteness
  enters only through `enc`. Depends on
  `Geb.Mathlib.Computability.Cobham.Cases`. `Classical.choice`-free.
- `Geb/Prototypes/Computability/CobhamFoldProto/Bound.lean` — the scan
  combinator at a linear growth bound. `Cobham.scan`'s bound child prepends
  `growth` bits to the recursion variable, admitting a state that exceeds the
  input by an additive constant only; `multRaw` is the `mult`-fold
  self-concatenation of that variable, built from `Cobham.concatCompRaw`, and
  `boundMulRaw` prepends `growth` bits to it, with `length_multSem` and
  `length_boundMulSem` giving their lengths exactly. `projOf` is the projection
  and `compOf`, `comp1Of` and `concatCompOf` the compositions the fold
  constructions are assembled from — the fixed-width one using `comp1Of`, the
  bitstring one all four — and `scan2Raw` with `wValid_scan2Raw` is the scan
  node at steps of arity two, which read the remaining word as well as the
  recursive
  value. `scanBRaw`, `scanBW` and `scanBSem` take the bound child as a
  parameter and lift arity-one steps into that node, `scanBRaw_boundRaw`
  identifying `Cobham.scanRaw` as the instance at the additive child, and
  `scanBSem_nil`, `scanBSem_cons` and `scanBSem_eq` hold at every bound child,
  `Cobham.evalValue`'s `boundedRec` clause not consulting it. `scanMul` and
  `scanMulOf` carry the bound `mult * |w| + growth`. `concat` is a generator of
  the subalgebra `Cobham.SmashFree` names, so the multiplicative bound stays
  inside it, which `Geb.CobhamFold.smashFreeBool_boundMulRaw` states at every
  multiplicity and growth.
  `semAt_compOf` reads a composition's meaning at every arity, as
  `semAt_prependOf`, `semAt_constAtOf`, `semAt_projOf` and
  `semAt_concatCompOf` do for their own combinators;
  `CobhamFoldProto/SelfDelim.lean`'s `stepWord_compOf` is its arity-one
  instance.
  `semAt_comp1Of` reads an arity-one expression's meaning at an `n`-ary
  argument, `CobhamFoldProto/SelfDelim.lean`'s `stepWord_comp1Of` being its
  arity-one instance. Depends on `Geb.Mathlib.Computability.Cobham.Scan`.
  `Classical.choice`-free.
- `Geb/Prototypes/Computability/CobhamFoldProto/Fold.lean` — the fold scan of a
  preorder spelling. `FoldScan` replaces `RankedAlphabet.Scan`'s pending count
  by a stack of carrier values and `foldScanStep` replaces the pop-push by an
  application of an algebra, `symOf` refining `RankedAlphabet.arOf` to the
  symbol and `arOf_eq_map_symOf` making the two scans branch alike. `toScan`
  projects onto `RankedAlphabet.Scan` by the stack's length, and
  `toScan_foldScanStep` proves it a step homomorphism at every carrier and
  algebra, `toScan_foldScanFinal` extending it to whole words. `Term.fold` is
  the algebra morphism out of the term algebra and `Term.fold_unique` its
  initiality. `foldScanFrom_code`, `foldScanFrom_ofFn` and `foldScanFrom_spell`
  establish that the stack's head is child zero, and `foldOut` with
  `foldOut_eq` identifies the fold with `RankedAlphabet.parse` followed by
  `Term.fold`. `width_mul_depth_add_length_buf_scanFinal_le` and its corollary
  `width_mul_depth_scanFinal_le` sharpen
  `RankedAlphabet.depth_scanFinal_le_length` by the alphabet's width, the
  invariant carrying the incomplete block's length.
  `mem_stack_foldScanFinal` reads the stack as holding only values the algebra
  produced, the completing pop being the only clause that pushes; it is what
  lets a growth condition be assumed of the scan's own values rather than of
  arbitrary arguments. Depends on
  `Geb.Mathlib.Data.Tree.Ranked.Preorder` and `Geb.Mathlib.Data.W.Basic`.
  `Classical.choice`-free.
- `Geb/Prototypes/Computability/CobhamFoldProto/Layout.lean` — the fold scan's
  state as a bitstring. `entryBits` gives each stack entry a `true` presence
  marker followed by the `p` encoding bits, `stackBits` concatenates them and
  `stateWordF` prefixes the liveness flag and `Cobham.bufBits`'s slot; the
  marker is what separates an entry from the `false` padding `Cobham.bits`
  supplies past a word's end, which a carrier value encoding to all `false`
  would otherwise be confused with. `dispatchWidthF` reads `R.maxArity + 1`
  entries, the extra one deciding whether a symbol's arity is available.
  `decodeStack`, `decodeStateAt` and `decodeStateF` invert the layout, with
  `decodeStateAt_stateWordF_of_lt` inverting it up to truncating the stack at
  the window; `dropCountF_take_stack` and `nextPrefixF_take_stack` show that
  truncation changes neither the bits dropped nor the bits prepended, and
  `stateWordF_foldScanStep_of_lt` gives a step as a bounded prefix rewrite.
  Depends on `Geb.Prototypes.Computability.CobhamFoldProto.Fold` and
  `Geb.Mathlib.Computability.Cobham.RankedTree`. `Classical.choice`-free.
- `Geb/Prototypes/Computability/CobhamFoldProto/Expr.lean` — the fold as an
  expression of Cobham's class. `foldStepF` dispatches on the state's leading
  bits with `Cobham.casesOf`, prepending the rebuilt prefix and dropping the
  consumed bits; `foldSemF` is the scan's meaning and `foldSemF_eq` identifies
  it with the fold scan's state word, `length_foldSemF_le` discharging the
  recursion bound at any multiplier meeting `p + 1 ≤ mult * R.width`.
  `foldExprF` and `foldExprOfF` are the scan as a member of `Cobham.C`.
  `readoutWidth`, `outWord`, `readState` and `readOf` are the readout, with
  `length_outWord`, `headD_outWord` and `bits_tail_outWord` giving its width,
  the marker separating its two branches and the recoverability of the value;
  `foldOutOf`, `foldOutExpr` and `foldOutSem` compose it onto the scan by
  `comp1Of`, and
  `foldOutSem_eq` with `foldOutSem_eq_parse` identify the expression's value
  with `RankedAlphabet.parse` followed by the fold, spelled by `outWord`.
  `Cobham.SmashFree` is not stated here; `CobhamFoldProto/SmashFree.lean` states
  it symbolically as `smashFree_foldOutExpr`.
  Depends on `Geb.Prototypes.Computability.CobhamFoldProto.Bound` and
  `Geb.Prototypes.Computability.CobhamFoldProto.Layout`. `Classical.choice`-free.
- `Geb/Prototypes/Computability/CobhamFoldProto/Degenerate.lean` — the fold at
  the terminal algebra. `encUnit`, `decUnit` and `algUnit` are the empty
  encoding of `Unit` and the terminal algebra; `dispatchWidthF_zero`,
  `readoutWidth_zero`, `stackBits_unit`, `stateWordF_unit`, `dropCountF_unit`
  and `nextPrefixF_unit` identify the dispatch window, the readout window, the
  stack's layout, the state word and both halves of a step with the
  recognizer's, and `foldOut_unit` with `foldOutSem_unit_eq_ite` place the
  accepted language at `RankedAlphabet.Valid`. The two are not one expression:
  `boundMulRaw_ne_boundRaw` separates the two bound children at multiplicity
  one, at every growth, and the rejecting words differ, `outWord` spelling both
  branches at the width `p + 1` where `Cobham.isRankedSem_eq_ite` gives the
  empty bitstring. Depends on
  `Geb.Prototypes.Computability.CobhamFoldProto.Expr`. `Classical.choice`-free.
- `Geb/Prototypes/Computability/CobhamFoldProto/SelfDelim.lean` — self-delimiting
  bitstrings in Cobham's class. `entryWord` spells a payload as its length in
  unary, a `false` sentinel, then the payload. `scan2W`, `scan2` and
  `scan2Sem` carry the scan node at steps of arity two, which read the remaining
  word in slot zero as well as the recursive value in slot one; `Cobham.scan`
  lifts arity-one steps and so exposes only the latter; the node `scan2Raw`
  itself is `Bound.lean`'s. `firstBitOf`,
  `unaryOf`, `takeUnaryOf`, `dropUnaryOf`, `dropEntryOf` and `takeEntryOf` are
  the parsing primitives, with `takeEntrySem_entryWord` and
  `dropEntrySem_entryWord` giving an entry's payload and remainder.
  `dropUnaryOf`, `dropEntryOf` and `takeEntryOf` read slot zero; `takeEntryOf`
  is the one whose use of it is least avoidable, its recursion appending a bit
  at
  the payload's end, which is not a head operation: the `concat` generator
  supplies the append and `firstBitOf` after `dropEntryOf` supplies the bit.
  `idOf` is the identity and
  `dropEntriesOf` with `entryOf` iterate the primitives to reach the `j`-th
  entry; the composition combinators they are built from live in
  `Geb/Prototypes/Computability/CobhamFoldProto/Bound.lean`. Every primitive's
  value is
  no longer than its argument, so each takes `Cobham.boundRaw 0` as its bound
  child, and each costs a pass over the whole word whatever it reads,
  `Cobham.evalRec` recursing to the empty word regardless.
  `two_mul_length_takeEntrySem_add_length_dropEntrySem_le` combines the two
  length bounds into the weighted one — a `true` lengthens the payload by at
  most one bit while the remainder loses one — which is what bounds a
  paramorphism step's contribution at an arbitrary argument rather than only at
  a fold's value. Depends on
  `Geb.Prototypes.Computability.CobhamFoldProto.Bound`. `Classical.choice`-free.
- `Geb/Prototypes/Computability/CobhamFoldProto/Variable.lean` — the fold at the
  carrier `List Bool`, with the algebra's operations supplied as expressions of
  Cobham's class, so the carrier is unrestricted. `stateWordV` is
  `Cobham.stateWord` of the projected state followed by a `false` sentinel and
  `stackWordV`'s self-delimiting stack, which keeps the pending count inside the
  dispatch window `Cobham.dispatchWidth` and so keeps the branch family the
  recognizer's width whatever the carrier; the sentinel stops
  `decodeState_stateWordV`'s run from continuing into the first entry's own
  unary prefix. `branchV` and `foldStepV` are one step, `stepWord_foldStepV`
  identifying it with `foldScanStep`, the algebra entering only through the
  hypothesis reading each expression's meaning as the carrier-level operation.
  `foldSemV`, `foldExprV` and `foldExprOfV` carry the scan, its bound discharged
  by `length_foldSemV_le` under the hypothesis that the pending values stay
  linear in the input — which is what linear space forces, the state holding
  every pending value. `readoutWidthV`, `outWordV` and `readOfV` are the
  readout, composed onto the
  scan by `foldOutOfV`, `foldOutExprV` and `foldOutSemV`, with `foldOutSemV_eq`
  identifying the expression's value with `Geb.CobhamFold.foldOut` spelled by
  `outWordV`. `algOfFixed` transports a fixed-width carrier's algebra and
  `foldOut_algOfFixed` relates the two at the shared semantic layer, the folds
  their algebras denote agreeing there up to the encoding, a corollary of
  `foldOut_map`, itself
  one of `Term.fold_map`; the two output words agree on an accepted word and
  differ on
  a rejected one at `p > 0`, coinciding at `p = 0`, so the agreement is stated
  at the `Option` level. `potential_foldScanStep_le`,
  `potential_foldScanFinal_le` and `stackSize_le_of_growth` discharge that
  linearity hypothesis from a per-symbol condition on the algebra alone — that
  each operation lengthens its arguments' total by at most a constant `c` — the
  scan's potential `R.width * stackSize + c * |buf|` rising by at most `c` per
  input bit and starting at zero. `length_fold_le_of_growth` bounds the folded
  value itself, `|Term.fold R alg t| ≤ c * t.size`, under the same condition.
  `potential_foldScanStep_le_of_invariant`,
  `potential_foldScanFinal_le_of_invariant` and
  `stackSize_le_of_growth_of_invariant` are those three at a growth condition
  restricted to values satisfying a predicate the stack's entries carry, which
  an algebra duplicating its children's payloads needs and the unrestricted
  form does not give; each unrestricted form is re-derived from its
  generalisation at the trivial predicate.
  `stepWord_dropEntriesOf_stackWordV_append` and
  `stepWord_entryOf_stackWordV_append` read the same layout followed by an
  arbitrary remainder, which a readout prefixing a presence marker leaves past
  the entries; they need `k ≤ st.length` where the totals do not, so both
  forms stand.
  Depends on
  `Geb.Prototypes.Computability.CobhamFoldProto.Bound`,
  `Geb.Prototypes.Computability.CobhamFoldProto.Fold`,
  `Geb.Prototypes.Computability.CobhamFoldProto.SelfDelim` and
  `Geb.Mathlib.Computability.Cobham.RankedTree`. `Classical.choice`-free.
- `Geb/Prototypes/Computability/CobhamFoldProto/SmashFree.lean` — membership of
  both constructions' expressions in the subalgebra `Cobham.SmashFree` names:
  `smashFree_foldOutExpr` unconditionally, at a symbolic alphabet and carrier
  width, and `smashFree_foldOutExprV` at a symbolic alphabet under the
  hypothesis that the algebra's own expressions are smash-free, the bitstring
  construction splicing them into its tree. `Cobham.smashFreeBool` is a
  `WType.elim` whose node clause applies `decide` to a quantification over
  `Cobham.sig.B`, and two obstructions stand between it and a symbolic claim.
  Instance search does not delta-reduce the semireducible `Cobham.sig` to match
  `Cobham.sig.B a` against `Cobham.sigFinitary`'s branches, which are stated at
  the literal `Cobham.Direction`, so `instFinEnumSigB` names the enumeration at
  the form the quantification reads; and the `WType.elim` does not reduce at a
  variable shape, so `smashFreeBool_mk_iff`
  splits the shape, giving at each shape but `smash` an equivalence between
  a node's smash-freeness and its children's. Those implications compose through
  the combinators, `smashFreeBool_casesRaw` carrying the branch family's
  recursion, to the two theorems above. With [Strahm2003] Theorem 1(2)'s
  left-to-right inclusion each is then computable simultaneously in polynomial
  time and linear space. Depends on
  `Geb.Prototypes.Computability.CobhamFoldProto.Expr` and
  `Geb.Prototypes.Computability.CobhamFoldProto.Variable`.
  `Classical.choice`-free.
- `Geb/Prototypes/Computability/CobhamFoldProto/Initial.lean` — the initial
  algebra's structure map at the carrier `List Bool`, and that map as an
  expression of Cobham's class. `algMk` is a symbol's block followed by its
  children's spellings, so `fold_algMk` reads `Term.fold` at it as
  `RankedAlphabet.spell` itself by `rfl`: `algMk` is the step `spell`'s own
  `WType.elim` runs, named apart from it, and the preorder encoding is the
  unique morphism from the term algebra into it by the initiality
  `Term.fold_unique` carries. The carrier is not itself initial, the
  spellings being a proper subalgebra of `List Bool`, so what the equation
  says is that `algMk` is the structure map transported along the encoding.
  `length_algMk` reads its growth as exactly `R.width`, and `foldOut_algMk`
  reads the fold as the identity on the recognized language. `flattenOf`
  concatenates an arity's slots, by `Nat.rec` on the arity with the
  arity-`n` tail composed against the shifted projections, and `mkOf`
  prepends the symbol's block to it; `semAt_flattenOf` and `semAt_mkOf` say
  what each computes. `growth_algMk`,
  `stackSize_algMk_le`, `smashFreeBool_flattenOf` and `smashFreeBool_mkOf`
  discharge the obligations `foldOutExprV` and `smashFree_foldOutExprV` take,
  the multiplier constraint `2 * R.width + 2 ≤ mult` remaining a hypothesis
  since the multiplier is the caller's. `foldOutSemV_algMk` characterises the
  expression's output word for every input word — `outWordV` of the input on
  the recognized language and the absence marker off it — without evaluating
  the readout's dispatch, and `smashFree_foldOutExprV_mkOf` places the
  expression in the subalgebra `Cobham.SmashFree` names. Depends on
  `Geb.Prototypes.Computability.CobhamFoldProto.SmashFree`.
  `Classical.choice`-free.
- `Geb/Prototypes/Computability/CobhamFoldProto/Destruct.lean` — the inverse of
  the initial algebra's structure map, as expressions of Cobham's class, and
  the paramorphism at the same representation. `codeOf` and `dropCodeOf` read
  a word's leading block and what follows it through a constant unary prefix
  that makes the word a self-delimiting entry whose payload is that block, so
  no dispatch over the block is needed. `algPara` is the paramorphism as a
  fold, at a carrier pairing a subterm's spelling with the step's value, the
  value delimited so the two are separable; the delimiting does not nest,
  each level reading only the spelling half of a child's value, which is what
  a value linear in the subterm needs, and `length_fold_algCh_le` establishes
  that linearity. `dropEntry_algPara` and `takeEntry_algPara` are its two
  laws and `algPara_eq_para` identifies it with `WType.para` at the step that
  sees each child's spelling in place of the subtree, so the recursion scheme
  is [Meertens1992]'s rather than one introduced here. `growth_algPara` gives
  the per-symbol growth `2 * cphi + R.width + 1` for a step bounded by its
  children's values, resting on `SelfDelim.lean`'s weighted bound and so
  holding at arbitrary arguments. `algCh` is the instance whose step returns
  the children's spellings, each delimited, and it is the one that fails the
  growth condition, duplicating its children's payloads;
  `five_mul_length_dropEntrySem_algCh_le` is the property of its outputs that
  replaces it; `Fold.lean`'s `mem_stack_foldScanFinal` carries that property
  along the scan, and `Variable.lean`'s potential chain, generalised there to
  take a predicate the stack's values satisfy, runs the argument with the
  growth condition so restricted, giving `stackSize_algCh_le` at the constant
  `chGrowth`, from which `length_fold_algCh_le` reads a subterm's own value
  at that subterm's spelling. `algChOf` computes `algCh` inside the class,
  reusing `Initial.lean`'s `flattenOf` through `compOf`;
  `smashFreeBool_algChOf` says that expression carries no `smash`, and
  `smashFreeBool_chFoldOf` and `smashFreeBool_childOf` carry that through the
  fold and the child reader, placing both in the subalgebra
  `Cobham.SmashFree` names. `childSem` and `childOf` read the `j`-th child's
  spelling, semantically and as an expression, `chFoldOf` carrying the fold
  the expression reads from and `stepWord_chFoldOf` its value; both readers
  are total, `childSem_of_le` and `stepWord_childOf_of_le` returning the
  empty word past the last child, and the expression's equations are stated
  in the "entries followed by an arbitrary remainder" form because the
  readout's presence marker is absorbed into the entry's unary prefix.
  `toSigma_mk` bridges mathlib's `WType.toSigma` to `RankedAlphabet.Term.mk`,
  `semAt_mkOf_spell` reads the constructor at the children's spellings as the
  spelling of the term they build, and `semAt_mkOf_childOf` closes the round
  trip: the constructor at the children the destructor reads returns the
  word, under `R.parse w = some (Term.mk R i ch)` with the symbol given
  rather than read. Depends on
  `Geb.Prototypes.Computability.CobhamFoldProto.Initial` and
  `Geb.Mathlib.Data.W.Basic`. `Classical.choice`-free.
- `Geb/Prototypes/Computability/SizeBounded/Basic.lean` — the function algebra
  `S(sbs₀, sbs₁)` of [Mazzanti2016] over bitstrings, whose expressions are
  the admissible trees of a slice polynomial functor signature with no
  further condition: the constants, projections and two size-bounded
  successors `sbs_b(x, y)`, prepending `b` to `x` when the result is no
  longer than `y`, closed under substitution and simultaneous recursion on
  notation. `Geb.SizeBounded.evalSRN` is the recursion, by `List.rec`, at a
  family of registers. `Geb.SizeBounded.NSI k f` states that `f` is
  non-size-increasing with constant `k`, and `Geb.SizeBounded.nsi_eval` proves
  it for every expression, with the constant `Geb.SizeBounded.nsiConst` read off
  the syntax: the bitstring form of the paper's Lemma 2.1. Where
  `Cobham.C` requires a bound to be proved for each `boundedRec` node, the
  algebra here has no side condition, non-size-increase being a theorem
  about every term rather than an obligation per recursion. Depends on
  `Geb.Mathlib.Computability.Cobham.Basic`, whose `Cobham.Sem` and
  `Cobham.transport` it reuses. `Classical.choice`-free.
- `Geb/Prototypes/Computability/SizeBounded/Combinators.lean` — each shape as a
  constructor of expressions of a declared arity, `Geb.SizeBounded.SOf`,
  carrying admissibility, so that no `decide` is discharged for an
  expression built from them; the tail, the four-way conditional and the
  diagonal on top of them; and the meaning equations, each a `rfl` except
  `Geb.SizeBounded.sem_srnOf`, whose step family is identified with the
  children's meanings by a case split on the bit. Depends on
  `Geb.Prototypes.Computability.SizeBounded.Basic`. `Classical.choice`-free.
- `Geb/Prototypes/Computability/SizeBounded/BitTree.lean` — the recognizer
  `Geb.BitTree.validBool` as an expression `Geb.SizeBounded.isBitTree` of the
  algebra: a simultaneous recursion with three registers, the unread input,
  the scanner's mode as a two-bit code, and the pending-tree count minus one
  in unary, run over the word as a counter with the word as parameter, so
  that the left-to-right scan is one linear pass with a constant step. The
  count is incremented by the size-bounded successor with the word as bound
  and never reaches it. `Geb.SizeBounded.regs_eq` is the invariant, the
  registers after a prefix holding the remaining word and the coded scanner
  state; `Geb.SizeBounded.isBitTreeSem_eq` gives the recognizer's value on both
  branches and `Geb.SizeBounded.isBitTreeSem_eq_singleton_iff` identifies the
  accepted words with the encodings of trees. `Geb.SizeBounded.nsi_isBitTree`
  is its non-size-increase by the closure theorem alone, at constant two.
  The polynomial-time, linear-space reading, [Mazzanti2016] Theorem 5.7, is
  `Geb.SizeBounded.Machine.computableInTimeAndSpace_sem`. Depends on
  `Geb.Prototypes.Computability.SizeBounded.Combinators` and
  `Geb.Prototypes.Computability.BitTree.Encoding`. `Classical.choice`-free.
- `Geb/Prototypes/Computability/SizeBounded/Cost.lean` — an evaluator of the
  algebra that accounts for its work: `Geb.SizeBounded.evalC` returns with
  each value the time taken and the greatest length of any value read or
  produced, `Geb.SizeBounded.valueC_eq` identifying its value with
  `Geb.SizeBounded.eval`. `Geb.SizeBounded.space_le` bounds every accounted
  length by the argument bound or the expression's constant, and
  `Geb.SizeBounded.time_le_poly` bounds the time by a polynomial in the
  argument bound, the polynomial `Geb.SizeBounded.timePoly` being read off the
  syntax with the constant: the bitstring form of [Mazzanti2016] Lemma 2.2
  in the model of the algebra's own evaluator, which holds one value per
  node at a time. The distance to a machine bound is the compilation of
  this evaluator into a multi-tape machine whose step and cell counts are
  those accounted for. Depends on
  `Geb.Prototypes.Computability.SizeBounded.Basic`. `Classical.choice`-free.
- `Geb/Prototypes/Computability/SizeBounded/Sharing.lean` — the evaluator
  with sharing: `Geb.SizeBounded.evalVec` evaluates each value once, holding
  the arguments of a substitution in a vector before entering the head and
  each stage of a recursion in the vector of `Geb.SizeBounded.runSRN`, where
  `Geb.SizeBounded.eval` passes both as functions and so re-evaluates a value
  at every reference, exponentially in the word's length for a recursion
  whose steps read several registers. `Geb.SizeBounded.evalVec_eq` and
  `Geb.SizeBounded.SOf.semVec_eq` identify its value with `Geb.SizeBounded.eval`,
  so it serves evaluation on longer words while the reference
  interpretation's equations apply unchanged. Depends on
  `Geb.Prototypes.Computability.SizeBounded.Cost` and
  `Geb.Prototypes.Computability.SizeBounded.Iteration`. `Classical.choice`-free.
- `Geb/Prototypes/Computability/SizeBounded/Machine.lean` — the machine
  calculus: a register holds a bitstring on a work tape in the reversed layout
  `Geb.SizeBounded.Machine.tapeOf`, cell `z` the word's `z`th bit from the end.
  `Geb.SizeBounded.Machine.Transforms` is the contract a program of the calculus
  meets: from a parked configuration holding a register valuation,
  `Geb.SizeBounded.Machine.RunsTo` a halted configuration holding the
  valuation's image under the program's transformer, within a step bound,
  whenever both valuations are within a length bound;
  `Geb.SizeBounded.Machine.Emits` restates the run by its emitted output.
  `Geb.SizeBounded.Machine.seq` and `Geb.SizeBounded.Machine.seqFin` sequence
  two programs and a finite family of them, composing their transformers; each
  is the machine `Turing.MultiTapeTM.ofTr` builds from a combinator of the
  components' transition functions, `Geb.SizeBounded.Machine.seqTr` and
  `Geb.SizeBounded.Machine.seqFinTr`, which is computable where the machine,
  reading Cslib's transitions chosen by choice, is not, and
  `Geb.SizeBounded.Machine.Emits.ofFamily` reads a run through a family of live
  configurations in closed form. `Register.lean` is `Classical.choice`-free;
  `Program.lean`, `Emit.lean`, `Seq.lean` and `SeqFin.lean` are listed in
  `GebMeta.classicalAllowedModules`: their statements mention
  `Turing.MultiTapeTM.runFrom`, `Turing.MultiTapeTM.outputString` and
  `Turing.MultiTapeNTM.RunPath.spaceUsedByTape`, each depending on
  `Classical.choice` through Cslib's `Turing.Cfg.inputSymbol` or mathlib's
  `Finset.image`. Depends on Cslib's
  `Computability.Machines.Turing.MultiTape.Deterministic` and on
  `Geb.Mathlib.Data.FinEnum`.
- `Geb/Prototypes/Computability/SizeBounded/Machine/Phase.lean` — the phase
  machines the primitives are sequenced from, each built by
  `Turing.MultiTapeTM.ofTr` from a named transition function and each with its
  closed-form run: `returnTape` returns a head to cell `0`
  (`Phase/Return.lean`); `clear` empties a register from a parked head
  (`Phase/Clear.lean`); `copyWalk` and `revWalk` copy a register, and its
  reverse, onto an empty one (`Phase/Walk.lean`); `sbsWalk` is the size-bounded
  successor's sweep (`Phase/Sbs.lean`); `writeBit` and `constWalk` write one bit
  and a constant word (`Phase/Write.lean`); `inRight`, `inBack` and `inLeft`
  load the input into a register (`Phase/Input.lean`); and `emitLeft` emits a
  register's word (`Phase/Output.lean`). Every module of the directory is listed
  in `GebMeta.classicalAllowedModules`: each phase's statements mention
  `Turing.MultiTapeTM.runFrom` and `Turing.MultiTapeTM.outputString`, each
  depending on `Classical.choice` through Cslib's `Turing.Cfg.inputSymbol`.
  Depends on `Geb.Prototypes.Computability.SizeBounded.Machine.Program`,
  `Geb.Prototypes.Computability.SizeBounded.Machine.Emit`,
  `Geb.Prototypes.Computability.SizeBounded.Machine.Seq` and
  `Geb.Prototypes.Computability.SizeBounded.Basic`.
- `Geb/Prototypes/Computability/SizeBounded/Machine/Primitives.lean` — the
  primitives sequenced from the phase machines, each transforming the register
  valuation by a `Function.update`: `Geb.SizeBounded.Machine.copy`
  (`Primitives/Copy.lean`), `Geb.SizeBounded.Machine.const`
  (`Primitives/Const.lean`), `Geb.SizeBounded.Machine.sbs`, at
  `Geb.SizeBounded.sbsSem` (`Primitives/Sbs.lean`), and
  `Geb.SizeBounded.Machine.copyRev`, at `List.reverse`
  (`Primitives/CopyRev.lean`), each with its `Transforms` contract. Every module
  of the directory is listed in `GebMeta.classicalAllowedModules`: each
  primitive's statements mention `Turing.MultiTapeTM.runFrom` and
  `Turing.MultiTapeTM.outputString`, each depending on `Classical.choice`
  through Cslib's `Turing.Cfg.inputSymbol`. Depends on
  `Geb.Prototypes.Computability.SizeBounded.Machine.Phase.Return`,
  `Geb.Prototypes.Computability.SizeBounded.Machine.Phase.Clear`,
  `Geb.Prototypes.Computability.SizeBounded.Machine.Phase.Walk`,
  `Geb.Prototypes.Computability.SizeBounded.Machine.Phase.Sbs` and
  `Geb.Prototypes.Computability.SizeBounded.Machine.Phase.Write`.
- `Geb/Prototypes/Computability/SizeBounded/Machine/Loop.lean` — the recursion
  loop: `Geb.SizeBounded.Machine.caseLoop` peels the bits of a register's word
  one at a time, from the head, running a body per bit and halting when the
  register empties (`Loop/Basic.lean`); its three control phases between two
  bodies (`Loop/Phases.lean`); one iteration, `caseLoop_iter`, composing the
  phases with a body's run (`Loop/Iter.lean`); and its contract,
  `Geb.SizeBounded.Machine.loopF` the transformer and `Transforms.caseLoop` the
  loop's `Transforms` statement, recursion on the register's word applying each
  bit's body in order (`Loop/Transforms.lean`). Every module of the directory is
  listed in `GebMeta.classicalAllowedModules`: each mentions
  `Turing.MultiTapeTM.runFrom` and `Turing.MultiTapeTM.outputString`, each
  depending on `Classical.choice` through Cslib's `Turing.Cfg.inputSymbol`.
  Depends on `Geb.Prototypes.Computability.SizeBounded.Machine.Program` and
  `Geb.Prototypes.Computability.SizeBounded.Machine.Phase.Return`.
- `Geb/Prototypes/Computability/SizeBounded/Machine/Compile.lean` — the
  compilation of the algebra into the calculus: `compile` folds the signature
  into a program by the slice W-type's eliminator, in the shape of the model
  fold `Geb.SizeBounded.eval` (`Compile/Basic.lean`); a program,
  `Geb.SizeBounded.Machine.Prog`, carries its state type, an enumeration of it,
  its initial state and its transition function, and its machine `Prog.tm` is
  the one `Turing.MultiTapeTM.ofTr` builds, so the compilation, through the
  program combinators `seqProg`, `seqFinProg`, `caseLoopProg` and the
  primitives', is computable, and `seqProg_tm` and its companions
  (`Compile/Correct.lean`) identify each combinator's machine with the machine
  combinator's; `stepBound` reads a step bound off the syntax
  (`Compile/Bound.lean`); `Correct` is the contract a compiled program meets
  (`Compile/Correct.lean`); the valuation a family of fresh writers produces
  (`Compile/Family.lean`); the substitution case, `correct_comp`
  (`Compile/Comp.lean`); the transformer of a recursion body,
  `srnBody_transforms` (`Compile/Body.lean`); the loop computes simultaneous
  recursion, `loopF_evalSRN` (`Compile/LoopEval.lean`); the valuation entering
  the loop, `srnInit_valuation` (`Compile/SrnInit.lean`); the recursion case,
  `correct_srn` (`Compile/Srn.lean`); and `SOf.correct`, that every expression's
  compilation meets the contract (`Compile/Theorem.lean`). `Basic.lean`,
  `Bound.lean`, `Family.lean`, `LoopEval.lean` and `SrnInit.lean` are
  `Classical.choice`-free; `Correct.lean`, `Comp.lean`, `Body.lean`, `Srn.lean`
  and `Theorem.lean` are listed in `GebMeta.classicalAllowedModules`, since
  their contracts are stated over `Transforms`, which mentions
  `Turing.MultiTapeTM.runFrom` and `Turing.MultiTapeTM.outputString`, each
  depending on `Classical.choice` through Cslib's `Turing.Cfg.inputSymbol`.
  Depends on `Geb.Prototypes.Computability.SizeBounded.Machine.SeqFin`,
  `Geb.Prototypes.Computability.SizeBounded.Machine.Primitives.Copy`,
  `Geb.Prototypes.Computability.SizeBounded.Machine.Primitives.Const`,
  `Geb.Prototypes.Computability.SizeBounded.Machine.Primitives.Sbs`,
  `Geb.Prototypes.Computability.SizeBounded.Machine.Primitives.CopyRev`,
  `Geb.Prototypes.Computability.SizeBounded.Machine.Loop.Basic`,
  `Geb.Prototypes.Computability.SizeBounded.Machine.Loop.Transforms`,
  `Geb.Prototypes.Computability.SizeBounded.Basic`, `Geb.Mathlib.Data.FinEnum`
  and `Geb.Mathlib.Computability.Cobham.Basic`.
- `Geb/Prototypes/Computability/SizeBounded/Machine/Bound.lean` — the two
  resources the compilation spends, read off an expression's syntax:
  `Geb.SizeBounded.Machine.regsBound` folds the register need of each node over
  the tree and identifies the result with the compiled program's register need,
  and `Geb.SizeBounded.Machine.isPolyBounded_stepBound` proves
  `Geb.SizeBounded.Machine.stepBound` bounded by a polynomial in the length
  bound, node by node from the closure lemmas of
  `Geb.SizeBounded.IsPolyBounded`. Depends on
  `Geb.Prototypes.Computability.SizeBounded.Machine.Compile.Basic`,
  `Geb.Prototypes.Computability.SizeBounded.Machine.Compile.Bound` and
  `Geb.Prototypes.Computability.SizeBounded.Cost`. `Classical.choice`-free.
- `Geb/Prototypes/Computability/SizeBounded/Machine/Wrapper.lean` — the machine
  of an expression: `Geb.SizeBounded.Machine.reader` loads the input into a
  register and parks its head, and `Geb.SizeBounded.Machine.writer` emits a
  register's word; `Geb.SizeBounded.Machine.machine` sequences the reader, the
  compiled program of a unary expression and the writer, over `regsBound e.1.1 +
  2` registers, the machine of the computable program
  `Geb.SizeBounded.Machine.machineProg` (`machine_eq_tm`, `machine_tr`).
  `Geb.SizeBounded.Machine.machine_emits` composes the reader's run, the
  compiled program's contract `Geb.SizeBounded.Machine.SOf.correct` and the
  writer's emission into the machine's emission of the expression's value. The
  module is listed in `GebMeta.classicalAllowedModules`: its statements mention
  `Turing.MultiTapeTM.runFrom` and `Turing.MultiTapeTM.outputString`, each
  depending on `Classical.choice` through Cslib's `Turing.Cfg.inputSymbol`.
  Depends on `Geb.Prototypes.Computability.SizeBounded.Machine.Seq`,
  `Geb.Prototypes.Computability.SizeBounded.Machine.Phase.Input`,
  `Geb.Prototypes.Computability.SizeBounded.Machine.Phase.Output`,
  `Geb.Prototypes.Computability.SizeBounded.Machine.Phase.Return`,
  `Geb.Prototypes.Computability.SizeBounded.Machine.Phase.Clear`,
  `Geb.Prototypes.Computability.SizeBounded.Machine.Compile.Theorem` and
  `Geb.Prototypes.Computability.SizeBounded.Machine.Bound`.
- `Geb/Prototypes/Computability/SizeBounded/Machine/Main.lean` —
  `Geb.SizeBounded.Machine.computableInTimeAndSpace_sem`: the meaning of a unary
  expression of the algebra is
  `Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength` with the identity
  encodings at a polynomial time bound and a linear space bound, witnessed by
  the machine `Geb.SizeBounded.Machine.machine` itself, over `Bool` and the
  finite state type its `FinEnum` instance enumerates, and the run
  `machine_emits` names. The machine reading of [Mazzanti2016] Theorem 5.7, for
  every unary expression, by the compiled program of the expression rather than
  the paper's Theorem 5.3 encoding of simultaneous recursion into a single one.
  The module is listed in `GebMeta.classicalAllowedModules`: its statement
  mentions `Turing.MultiTapeTM.ComputableInTimeAndSpace`, which depends on
  `Classical.choice` through Cslib's `Turing.Cfg.inputSymbol`. Depends on
  `Geb.Prototypes.Computability.SizeBounded.Machine.Wrapper`.
- `Geb/Prototypes/Computability/SizeBounded/Machine/Exec.lean` — an executable
  configuration: `Turing.Cfg` carries its tapes and heads as functions, so
  `Turing.MultiTapeTM.stepOfTr` builds each successor's fields as closures over
  its predecessor's and an iteration costs exponential time in the step count;
  `Geb.SizeBounded.Machine.ExecCfg` holds each tape as a `Std.HashMap` and the
  heads as a `Vector`, computing every field once per step, so an iteration
  costs linear time. `Geb.SizeBounded.Machine.ExecCfg.toCfg` sends an executable
  configuration to the configuration it denotes, and
  `Geb.SizeBounded.Machine.execStep` steps by a transition function, and
  `Geb.SizeBounded.Machine.toCfg_execStep` and `toCfg_execStep_iterate` identify
  it and its iterates with `Turing.MultiTapeTM.stepOfTr` under that denotation,
  and `toCfg_execStep_iterate_eq_runFrom` with the run of any machine whose
  transition agrees with the function. The module is listed in
  `GebMeta.classicalAllowedModules`: its statements mention
  `Turing.MultiTapeTM.runFrom`, which depends on `Classical.choice` through
  `Turing.MultiTapeTM.step`. Depends on
  `Geb.Prototypes.Computability.MultiTape.OfTr`,
`Geb.Prototypes.Computability.MultiTape.OutputString`, Cslib's
  `Computability.Machines.Turing.MultiTape.Deterministic` and
  `Std.Data.HashMap.Lemmas`.
- `Geb/Prototypes/Computability/SizeBounded/Logspace.lean` — the algebra
  `[I, C_W; comp, simn]` of [Kristiansen2005], whose functions are the
  logarithmic-space ones, as the successor-free subalgebra
  `Geb.SizeBounded.Logspace.LOf` of `Geb.SizeBounded.S`, membership being the
  fold `Geb.SizeBounded.Logspace.sbsFree` (`Logspace/Basic.lean`); the
  paper's Lemma 4.5, `Geb.SizeBounded.Logspace.length_le_or_suffix`, that a
  value longer than the expression's constant is an end segment of an
  argument (`Logspace/EndSegment.lean`); and the representation
  `Geb.SizeBounded.Logspace.Rep` of a value as a word before an end segment
  of the input named by its length, with the interpretation
  `Geb.SizeBounded.Logspace.evalRep` of every expression on
  representations, which `Geb.SizeBounded.Logspace.den_repSem` identifies
  with the meaning on words, `validAt_repSem` keeps within the input and
  `wordBounded_repSem` keeps within the constant (`Logspace/Rep.lean`). The
  three modules are `Classical.choice`-free. Depends on
  `Geb.Prototypes.Computability.SizeBounded.Basic` and
  `Geb.Prototypes.Computability.SizeBounded.Cost`.
- `Geb/Prototypes/Computability/SizeBounded/Logspace/Machine.lean` — the
  calculus the subalgebra compiles into, over the register machines of
  `Geb.Prototypes.Computability.SizeBounded.Machine`: a logical register is a
  word tape and a counter tape, the counter holding an end segment length in
  binary, `Geb.SizeBounded.Logspace.Machine.counterWord`
  (`Machine/Counter.lean`); `Geb.SizeBounded.Logspace.Machine.TransformsIn` is
  the contract of a program whose transformer reads the input, with the input
  head parked at the blank before the input, and its sequencing combinators
  (`Machine/Contract.lean`); `Geb.SizeBounded.Logspace.Machine.whileNonblank`
  loops a body while a probed cell reads a symbol, the machine
  `Turing.MultiTapeTM.ofTr` builds from the computable `whileNonblankTr` of the
  body's transition, as every combinator of the directory is built from its
  transition-level counterpart, and `TransformsIn.whileReg` is its contract by
  the iterate of the body's transformer (`Machine/While.lean`);
  `Geb.SizeBounded.Logspace.Machine.caseProbe` branches on a probed cell
  (`Machine/Branch.lean`); the phases increment and decrement a counter in
  place, move the input head, read one input bit and emit the input from the
  head (`Machine/Phase.lean`); the primitives pop and push a bit, seek the input
  head to a counter's cell, read the bit there, count the input's length and
  emit the end segment a counter names (`Machine/Primitives.lean`); the
  compilation `Geb.SizeBounded.Logspace.Machine.compile` folds the signature
  into a program of the core calculus, `Geb.SizeBounded.Machine.Prog`,
  computably, in the shape of `Geb.SizeBounded.Logspace.evalRep`, a recursion
  node running its bases and then two loops, the first over the end segment
  lengths reading the input bit at each and the second over the word's bits, and
  `Geb.SizeBounded.Logspace.Machine.LOf.correct` proves every expression's
  compilation meets the contract `Geb.SizeBounded.Logspace.Machine.Correct`,
  with the tape need and the step bound read off the syntax and the step bound
  polynomial in the input's length at a fixed word bound
  (`Machine/Compile.lean`); `Geb.SizeBounded.Logspace.Machine.machine` sequences
  the count of the input's length, the compiled program of a unary expression,
  the writer of the output register's word and the emitter of its end segment,
  the machine of the computable program `machineProg`, and `machine_emits`
  composes their runs (`Machine/Wrapper.lean`); and
  `Geb.SizeBounded.Logspace.Machine.computableInTimeAndSpace_sem` proves the
  meaning of every unary expression of the subalgebra
  `Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength` with a polynomial time
  bound and a space bound linear in the input's binary size: the soundness half
  of [Kristiansen2005] Theorem 4.1 (`Machine/Main.lean`). `Counter.lean` and
  `Compile/Bound.lean` are `Classical.choice`-free; every other module of the
  directory is listed in `GebMeta.classicalAllowedModules`, since its statements
  mention `Turing.MultiTapeTM.runFrom` and `Turing.MultiTapeTM.outputString`,
  each depending on `Classical.choice` through Cslib's `Turing.Cfg.inputSymbol`.
  Depends on `Geb.Prototypes.Computability.SizeBounded.Logspace.Rep`,
  `Geb.Prototypes.Computability.SizeBounded.Machine.Compile.Correct`,
  `Geb.Prototypes.Computability.SizeBounded.Machine.Wrapper` and
  `Geb.Prototypes.Computability.SizeBounded.Machine.Exec`.
- `Geb/Prototypes/Computability/SizeBounded/Logspace/Combinators.lean` — the
  tail, the four-way conditional and the diagonal of
  `Geb.Prototypes.Computability.SizeBounded.Combinators` as expressions of
  the subalgebra, `Geb.SizeBounded.Logspace.tailL`, `condL`, `cond4L`,
  `tailAppL` and `diagL`, each the expression of `Geb.SizeBounded.S` paired
  with its successor-freeness, and the meanings of the subalgebra's
  constructors. `Classical.choice`-free. Depends on
  `Geb.Prototypes.Computability.SizeBounded.Logspace.Basic`.
- `Geb/Prototypes/Computability/SizeBounded/Logspace/SuffixCounter.lean` — a
  number no greater than the input's length as the input dropped by it, the
  subalgebra's monotone counter, which the compiled machine holds as a
  binary counter bounded by the input's length: raising the number by one
  is the tail, and `Geb.SizeBounded.Logspace.dropBy`, a word dropped by the
  length of another, compares two counters by the emptiness of the result,
  `drop_drop_length_eq_nil_iff`; `Geb.SizeBounded.Logspace.dbl` doubles a
  counter by a recursion over the word, `sem_dbl_drop`, and
  `Geb.SizeBounded.Logspace.bitApp` doubles and raises it by a bit,
  `bitSem_drop`, which reads a binary field into a counter.
  `Classical.choice`-free. Depends on
  `Geb.Prototypes.Computability.SizeBounded.Logspace.Combinators`.
- `Geb/Prototypes/Computability/SizeBounded/Logspace/EliasTree.lean` — the
  recognizer `Geb.BitTree.Elias.validBool` of the Elias-length tree encoding
  as an expression `Geb.SizeBounded.Logspace.EliasTree.isEliasTree` of the
  subalgebra: one instance of the completeness half of [Kristiansen2005]
  Corollary 4.8, whose existence the binary-counter machine
  `Geb.BitTree.EliasBinary.machine` establishes. The streaming scanner
  `Geb.BitTree.Elias.Scanner.step` is restated on monotone counters,
  `Geb.SizeBounded.Logspace.EliasTree.advance`, the forks and the completed
  leaves in place of the pending count and a width, a count rising to it
  and a value in place of each header field's remaining count and value;
  its projection `toState` commutes with the scanner under the invariant
  `Valid`, which bounds every counter by the bits read
  (`EliasTree/Scanner.lean`). The expression is a simultaneous recursion
  with seven registers over the word as counter and parameter, the unread
  input, the phase as a three-bit code, and the five counters each as the
  word dropped by its number (`EliasTree/Expr.lean`). `regs_eq` is the
  invariant, that after a prefix the registers hold the remaining word and
  the encoded counters on it, and `isEliasTreeSem_eq_singleton_iff` that
  the expression returns `[true]` exactly on the encodings of trees
  (`EliasTree/Correct.lean`). `computableInTimeAndSpace_isEliasTree` reads
  off the subalgebra's soundness theorem that the recognizer is computable
  in polynomial time and logarithmic space (`EliasTree/Machine.lean`,
  listed in `GebMeta.classicalAllowedModules` as `Machine/Main.lean` is).
  The other modules of the directory are `Classical.choice`-free. Depends
  on `Geb.Prototypes.Computability.SizeBounded.Logspace.SuffixCounter`,
  `Geb.Prototypes.Computability.BitTree.Elias.ScannerCorrect` and
  `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.Main`.
- `Geb/Prototypes/Computability/SizeBounded/Logspace/WTree.lean` — the
  recognizer of the W-trees of a coded signature, specified as a
  composition of streaming scans. `Geb.SizeBounded.Logspace.WTree.CodedSig`
  is a finitary slice polynomial endofunctor with an injective bitstring
  code of its shapes and a decoder; `CodedSig.spell` spells a raw W-tree as
  the Elias-length encoding of a binary tree of labels, a node being the
  left spine of one fork per child over the leaf carrying its shape's code,
  so that the node reads as its arity in unary, the delta-coded length of
  the label, the label and the children (`WTree/Spell.lean`).
  `CodedSig.isW_iff` characterizes the spellings of admissible W-trees as
  the encodings of binary trees whose labels decode to shapes of the arity
  their spines have, `CodedSig.labelsOk`, and whose children's labels lie
  over the input indices their parents' labels prescribe,
  `CodedSig.edgesOk`, both computed by the fold `CodedSig.info`.
  `WTree/Events.lean` reads the four events a bit raises at the streaming
  scanner, the tags, the completion of a header and the completion of a
  leaf, and extends the scanner by a register updated at events,
  `Geb.SizeBounded.Logspace.WTree.extStep`, with the segment lemmas placing
  the events at the last bit of a header and of a payload.
  `WTree/Positions.lean` locates every node's label and children in an
  encoding, `Geb.SizeBounded.Logspace.WTree.roseAt`, and
  `CodedSig.labelsOk_iff_nodes` and `CodedSig.edgesOk_iff_nodes` restate
  the two conditions on the words at the locations. `WTree/Nodes.lean` is
  the scan over the nodes, a fork count and a flag conjoined with a check
  at each node's label with its arity, `nodeScan_ok_iff`;
  `WTree/Children.lean` is the scan over one node's children, which finds
  them after the node's payload by a fork count and a leaf count kept from
  each child's beginning, the child ending when the leaves exceed the forks
  by one, `childScan_ok_iff`. `CodedSig.recognize` composes the streaming
  scanner with the node scan whose check is the label condition and the
  child scan, and `CodedSig.recognize_iff` is its specification. Every scan
  reads the word from its beginning with a fixed number of counters
  bounded by its length, the child scan once per node, which is the form a
  logarithmic-space algorithm takes. The scans are then written as
  expressions of the subalgebra. `WTree/ExprBase.lean` reads the events off
  the monotone counters, `Geb.SizeBounded.Logspace.WTree.eventC`, agreeing
  with those read off the scanner's state; lifts the seven Elias steps to a
  larger step arity, `liftBy`, so that their step lemmas apply unchanged;
  and supplies `eventStep`, a register step given by its value at each
  event, with the dispatches, comparisons of counters held as end segments,
  `eqSeg` and `isZeroSeg`, and flags as words. `WTree/NodeExpr.lean` is the
  node scan as a simultaneous recursion with nine registers, the check at a
  node a parameter of arity four, and `NodeExpr.nodeScanExprSem_eq` its
  value; `WTree/ChildExpr.lean` is the child scan with twelve registers and
  four parameters, the edge check a parameter of arity six, and
  `ChildExpr.childScanExprSem_eq` its value, each register's step proved
  against the abstract update mode by mode and event by event.
  `WTree/RecognizeExpr.lean` composes them, `recognizeExpr`, and
  `CodedSig.recognizeExprSem_eq_singleton_iff_isW` shows the expression
  accepts exactly the spellings of admissible W-trees when its two
  parameters compute the signature's label and edge conditions,
  `CodedSig.ComputesLabel` and `CodedSig.ComputesEdge`; the machine reading,
  polynomial time and logarithmic space, is
  `CodedSig.computableInTimeAndSpace_recognize` (`WTree/Machine.lean`,
  listed in `GebMeta.classicalAllowedModules` as `EliasTree/Machine.lean`
  is). `WTree/Numeral.lean` codes a number for a shape's numeric fields,
  `Geb.SizeBounded.Logspace.WTree.Numeral.natCode`, the gamma code of one
  more than its binary size followed by its bits least significant first,
  with the reader `readNatCode` and the injectivity of the code;
  `WTree/NumScan.lean` scans a word for a coded number at a position with
  counters bounded by the word's length, `Numeral.nrun`, recording the
  number's bit at an index, its canonicality and the position after it,
  and `Numeral.nrun_natCode` and `Numeral.nrun_done` are its soundness and
  completeness; `WTree/NumScanExpr.lean` is that scanner as a simultaneous
  recursion with eight registers over the word, with the bit at the index,
  the acceptance and the end position as expressions of arity three,
  `NumExpr.numHit`, `NumExpr.numOk` and `NumExpr.numEnd`, and
  `NumExpr.num_natCode` and `NumExpr.num_of_ok` their meanings.
  `WTree/BitFold.lean` is a lockstep fold over the indices of the bits of
  three coded numbers, `BitFold.bitFold`, a simultaneous recursion over
  the word that reads the three bits at each index and updates registers
  by an expression given as a parameter, with `BitFold.sem_bitFold` its
  value as an iteration. Each number carries two registers, a pointer at
  the bit it has reached and a mask as long as the run of bits to read,
  both advanced by a tail at every level, so that a bit is a dispatch on a
  register rather than a scan of the numeral, `BitFold.segBit`. The bases
  are a parameter: `BitFold.codeScan` reads a numeral's code from its
  position, which the code's injectivity makes sufficient for equality and
  which the scanner's end position alone delimits, and `BitFold.payScan`
  reads its payload, which the order, the sum and the reading into a
  counter need aligned by index, `BitFold.codeBit_natCode` and
  `BitFold.payBit_natCode` identifying each on a word holding a code;
  `WTree/NumBits.lean` relates the scanner's bits
  to `Nat.testBit`, the remainders modulo powers of two and the binary
  size; `WTree/NumArith.lean` instantiates the fold as the equality test,
  the order test and the reading of a numeral into a counter, an end
  segment of the word, `NumArith.natEq`, `NumArith.natLt` and
  `NumArith.natValue`, each proved against the numbers on a word holding
  their codes; and `WTree/NumSum.lean` instantiates it as a ripple-carry
  check of a numeral against the sum of two others and a carry in,
  `NumSum.natSum`. `WTree/Sig.lean` codes the algebra's own signature,
  `Sig.sigCoded`: a shape's code is a three-bit tag, its numeric fields as
  coded numbers, and for a constant its word, with a decoder and an
  explicit enumeration of each shape's directions whose count and order
  compute by unfolding. `WTree/SigLabel.lean` is the label check of that
  signature as an expression of arity four, `SigLabel.labelOk`, which reads
  the tag, scans the fields from successive positions, compares the last
  field's end with the label's end, decides the constraints of a
  projection and a recursion, and compares the arity with a field read
  into a counter; `SigLabel.computesLabel` is its correctness at sound
  locations. The location soundness the comparisons with a label's end
  need, `Loc.Sound`, is what every node label of an encoding satisfies,
  `nodes_sound` (`WTree/Positions.lean`), which is why
  `CodedSig.ComputesLabel` and `CodedSig.ComputesEdge` quantify over sound
  locations, the edge condition only where both labels decode.
  `WTree/SigEdge.lean` is the edge check as an expression of arity six,
  `SigEdge.edgeOk`, comparing a child's arity with the field or the sum of
  fields the parent requires at the child's position, with
  `SigEdge.computesEdge` its correctness; and `WTree/SigCheck.lean` composes
  them into `SigCheck.sigRecognizer`, an expression of the subalgebra that
  accepts a word exactly when it spells an expression of the algebra,
  `SigCheck.sigRecognizer_iff`, hence the spelling of every expression of
  the subalgebra, its own included, `SigCheck.sigRecognizer_self`; and
  `SigCheck.computableInTimeAndSpace_sigRecognize` reads off the machine
  bound for it, polynomial time and logarithmic space
  (`WTree/SigMachine.lean`, listed in `GebMeta.classicalAllowedModules` as
  `WTree/Machine.lean` is). The other modules of the directory are
  `Classical.choice`-free.
  Depends on `Geb.Mathlib.Data.PFunctor.Slice.W`,
  `Geb.Mathlib.Data.PFunctor.Univariate.Finitary`,
  `Geb.Prototypes.Computability.BitTree.Elias.ScannerCorrect`,
  `Geb.Prototypes.Computability.SizeBounded.Logspace.EliasTree.Correct`,
  `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.Main` and
  `Mathlib.Data.Nat.Bitwise`.
- `Geb/Prototypes/RoseTree/` — the representation of the language's values,
  rose trees of bitstrings, whose design record is the manual chapter
  `manual/GebManual/ValueRepresentation.lean`. `Basic.lean` defines
  `Geb.RoseTree α` as the W-type of the signature `α × ℕ` with a position
  below the arity as direction, its list-of-children constructor
  `Geb.RoseTree.node` and projections, the induction `Geb.RoseTree.ind` and
  the fold `Geb.RoseTree.elim` with the paramorphism `Geb.RoseTree.para`,
  whose step also sees each child as a tree; it generalizes `Geb.Rose k` of
  `Geb/Prototypes/ConcreteSyntax.lean`, whose labels are `Fin k`.
  `Decorated.lean` decorates each node with a value beside its label
  (`Geb.RoseTree.Decorated`), the cofree recursive comonad on the rose
  functor [UustaluVene2011]: the counit `Geb.RoseTree.extract`, the
  redecoration `Geb.RoseTree.redecorate` with the laws of its extension,
  and the erasure `Geb.RoseTree.erase`, which redecoration leaves fixed.
  `Unify.lean` reads rose trees over the labels `α ⊕ ℕ` as first-order
  terms with metavariables (`Geb.RoseTree.Meta`) and unifies a list of
  equations between them by Robinson's algorithm [Robinson1965], a step
  function iterated within a budget whose exhaustion is reported apart
  from a failure to unify (`Geb.RoseTree.unify`).
  `Bits.lean` represents a bitstring label by its enumeration index
  `Geb.Oitavem.rank`, a natural number that is an unboxed scalar in Lean's
  runtime up to sixty-two bits, and states length, bit access,
  concatenation, prefix and suffix as arithmetic on it, each proved to agree
  with the list operation (`Geb.Bits.length_rank`, `Geb.Bits.getBit_rank`,
  `Geb.Bits.append_rank`, `Geb.Bits.take_rank`, `Geb.Bits.drop_rank`).
  `Spine.lean` rotates a rose tree to the binary tree of
  `Geb.BitTree.Tree` whose left spines carry the children
  (`Geb.RoseTree.equivBin`), so that the Elias-length encoding serializes
  rose trees (`Geb.RoseTree.wire`), injectively
  (`Geb.RoseTree.wire_injective`), with `Geb.BitTree.Elias.validBool` as
  the recognizer of exactly the serialized trees
  (`Geb.RoseTree.validBool_iff_wire`). `Packed.lean` writes the same bits
  into a byte buffer at word level, `Geb.Packed.encode`, and reads them
  back by a streaming fold over the buffer's words with a mode,
  `Geb.Packed.run`, giving the recognizer `Geb.Packed.recognize` and the
  decoder `Geb.Packed.decode`; their agreement with the list forms is
  tested in `GebTests/Prototypes/RoseTree.lean`, not proved.
  `PackedBits.lean` states the writer's bits (`Geb.Packed.encode_spec`),
  `PackedDecode.lean` the reader's steps through them
  (`Geb.Packed.foldl_treeBits`), and `PackedWords.lean` the reader by
  words as the reader by bits (`Geb.Packed.run_eq`), so that the decoder
  retracts the serialization (`Geb.Packed.decode_encode`).
  `PackedShared.lean` reads the same bits keeping one copy of each distinct
  subtree (`Geb.Packed.decodeShared`), as the runner reads a cache and a
  certificate (`Geb.Kernel.readImageShared`), and writes them a node at a time
  from a stack (`Geb.Packed.encodeStreamed`), as the runner writes a cache and
  a certificate (`Geb.Kernel.writeImageStreamed`). `PackedSharedEq.lean`
  proves the reader the decoder for every count below `2 ^ 64`
  (`Geb.Packed.decodeShared_eq`), so that the runner's image reader is
  `Geb.Kernel.readImage` (`Geb.Kernel.readImageShared_eq`); the writer is
  tested against the encoder. `Geb.Packed.sharing` gives a tree
  as itself with one copy of each distinct subtree
  (`Geb.Packed.sharing_eq`), and the runner resumes a development through
  it (`GebHost.Authoring.resumeSharing_sharing`). The
  executable `rosebench` (`RoseBenchMain.lean`) times the operations, and
  `prototypes/rust/rosetree/` is the same serialization and a pointer tree
  in Rust, tested against byte vectors of the Lean encoder, with its own
  benchmark. No declaration depends on `Classical.choice`.
  Depends on `Geb.Prototypes.Computability.Oitavem.Word`,
  `Geb.Prototypes.Computability.SizeBounded.Logspace.WTree.Spell`,
  `Geb.Prototypes.Computability.BitTree.EliasBinary.Bound` and
  `Mathlib.Data.W.Basic`.
- `Geb/Prototypes/Bootstrap.lean` — computation-equality certificates as
  rose trees with byte-sized rule tags and natural-number payloads.
  `Geb.Bootstrap.infer` checks reflexivity, one triage reduction,
  symmetry, and transitivity; `Geb.Bootstrap.check_sound` proves that
  accepted endpoints represent expressions related by contextual
  computation equality. This is a fragment, not a free-topos kernel.
  [The bootstrap chapter](../manual/GebManual/Bootstrap.lean) records the
  seed boundary, external representations, the survey, and the plan.
  Depends on `Geb.Prototypes.Computability.Triage.Bitstrings`,
  `Geb.Prototypes.Computability.Oitavem.Word`,
  `Geb.Prototypes.RoseTree.Basic`, and `Mathlib.Logic.Relation`.
- `Geb/Prototypes/Kernel/` — the bootstrap kernel, System T over rose trees
  with natural-number labels, whose terms and types are themselves rose
  trees. `Basic.lean` gives the denotation of types (`Geb.Kernel.Ty.den`)
  and the checker-evaluator `Geb.Kernel.infer`, one paramorphism over a
  term returning its type with its denotation, so that evaluation agrees
  with the denotation by construction; the kernel's constants are plain
  Lean functions in `Geb.Kernel.Const`, which the denotations apply at
  the denotations of their types; the labels of the constructors and the
  indices of the primitives are named in `Geb.Kernel.Label` and
  `Geb.Kernel.Prim`; the primitives `Geb.Kernel.prims`
  operate on labels and children, lists carry their right fold and their
  case analysis, the fold of
  trees denotes `Geb.RoseTree.elim` over the list of children's results, the
  fold whose step sees the node (`Geb.Kernel.Const.para`,
  `Geb.Kernel.Const.para_node`) the same fold at pairs of a rebuilt node and
  its result, and iteration repeats a step as often as a label's value.
  `Loading.lean` states a program's loading as a fold of one step
  (`Geb.Kernel.loadStep`), and `LoadCommand.lean` declares the loading one
  definition at a time beyond the definitions earlier modules declare
  (`Geb.Kernel.LoadCommand.declareLoading`, the command `geb_load`, which
  reads a program's image): each global is the computed type, declared as
  a type tree, with the definition's mirror, and the step appending it is a
  theorem in the loading mode `proof`, proved by the checker-evaluator's
  equation at each node of the definition
  (`Geb.Kernel.LoadCommand.proveNode`, with the equations of
  `Geb/Prototypes/GoedelT/Equations.lean` and those of a variable, a
  primitive and a reference in `Loading.lean`), which the kernel checks,
  and an axiom in the mode `native` (`docs/rules/ci-and-workflow.md`
  § Loading modes).
  `Reader.lean` reads programs, sequences of named definitions and of type
  and numeral abbreviations in S-expressions over lists of characters,
  read from the authoring profile (`Geb.Kernel.readSExps`), rejecting a
  name reserved or declared before, resolving names to de Bruijn indices,
  references and primitives and expanding lists of binders, local
  bindings and numeral abbreviations (`Geb.Kernel.readProgram`), with a
  non-numeral atom in a quoted datum standing for its characters' codes
  (`Geb.Kernel.readDatum`), loads them in order
  (`Geb.Kernel.load`), and applies the last to an input tree
  (`Geb.Kernel.runMain`). `Image.lean` stores a program as one tree
  (`Geb.Kernel.bundle`), writes and reads its image, a header with separate
  format and kernel-profile versions
  over the word-level serialization (`Geb.Kernel.writeImage`,
  `Geb.Kernel.readImage`), runs a bundle's named definition
  (`Geb.Kernel.runEntry`), and reads a program's definitions from an
  image spelled in hexadecimal (`Geb.Kernel.definitionsOfHex`), as a
  generated module holds one; `Command.lean` is the host driver of the
  executable `geb-kernel`, which builds images from source and runs them
  on files. Format 2 explicitly identifies profile `geb-kernel/v1`, which
  format 1 implies. `geb-kernel migrate-image INPUT OUTPUT` validates
  either format and writes format 2 without changing the bit count or
  payload; `Geb.Kernel.readImage_migrateImage` proves preservation of the
  decoded tree. `ImageRetract.lean` proves that the reader retracts the
  writer (`Geb.Kernel.readImage_writeImage`). Unsupported formats and
  profiles are rejected. Preservation
  records compare images after this header migration without rewriting the
  archived files. `Geb.Kernel.Command.runFile` applies a function of
  trees to a file. `Requests.lean` states the protocol of the requests a
  program makes of its host: a program is a step of type `T → T` from an
  event, its start with the protocol's version and its arguments or its
  resumption with a state and a request's result, to an action, its end
  with an exit status or a request to read or write a file with the state
  to resume in, each a tree in the datatype language's representation
  (`Geb.Kernel.Requests.decodeAction`, `Geb.Kernel.Requests.next`), and
  decodes a path's bytes as UTF-8 [RFC3629]
  (`Geb.Kernel.Requests.pathText`). `GebHost/Requests.lean` performs the
  requests on the file system, a missing file or a refused access being a
  result the program receives, and runs a step from its start to its end
  (`GebHost.Requests.interact`), as `geb-kernel interact IMAGE NAME
  ARGUMENT…` and `geb-author interact MANIFEST NAME ARGUMENT…` do;
  `geb-author run MANIFEST NAME INPUT OUTPUT` compiles a manifest's
  program and applies a definition to a file, and `geb-kernel entries
  MANIFEST` lists its entry points. `examples/requests/` is a program that
  reads the file an index names and writes it to an output, writing a
  line of its own where that file is missing, through the datatypes of
  the shared library's module `Requests` (`library/Requests.geb`)
  (`GebTests/Prototypes/Kernel/Requests.lean`,
  `scripts/tests/test-requests.sh`). `Manifest.lean` reads a program's
  manifest, its edition, the profile of its sources, its sources in order
  and its entry points (`Geb.Kernel.Manifest.parse`),
  which the host driver, the executables `geb-compile` and `geb-fmt` and,
  by the term of `ManifestCommand.lean`, the tests read
  (`scripts/tests/test-manifest.sh`). `Subst.lean` weakens terms and
  substitutes for their innermost variable, through one traversal replacing variables
  (`Geb.Kernel.trav`), and proves both agree with the denotation
  (`Geb.Kernel.infer_wk`, `Geb.Kernel.infer_subst`). `Eval.lean` is a
  big-step evaluator of kernel terms with fuel, whose values are trees,
  functions as closures, and proves it adequate to the denotation by
  Tait's method [Tait1967]: a logical relation between values and
  denotations, by recursion on types, whose fundamental lemma gives every
  term the kernel types a value related to its denotation at some level of
  fuel, so that each definition of a loaded program evaluates to a value
  related to its global (`Geb.Kernel.Eval.load_rel`) and the evaluator
  computes every loaded global from trees to trees
  (`Geb.Kernel.Eval.eval_apply`). `Hole.lean` checks
  a proposed filling of the innermost free variable against its expected
  type and the sketch's context (`Geb.Kernel.fillHole`), and proves
  acceptance of well-typed inputs and the type and denotation of every
  accepted result (`Geb.Kernel.fillHole_of_infer`,
  `Geb.Kernel.infer_fillHole`). `Holes.lean` checks a program with holes,
  `?name`, each standing for a term in the context of its first
  occurrence: it lifts each occurrence to the application of a variable to
  that context's names, so that the kernel's resolution reads every
  definition, types the program by the equations of its terms' typing,
  solved by unification [Wand1987], and reports each hole's context and
  expected type (`Geb.Kernel.Holes.check`, `Geb.Kernel.Holes.Report`). A
  program is accepted only when its completion, each hole replaced by the
  closure of a term of its type, loads under `Geb.Kernel.load`
  (`Geb.Kernel.Holes.load_completion`). Filling a hole substitutes the
  closure of a term written in its context for the hole's variable
  (`Geb.Kernel.Holes.fill`), which denotes the program at the filling's
  value and captures no variable (`Geb.Kernel.Holes.infer_fillAt`,
  `Geb.Kernel.Holes.infer_fillAt_closed`), and `geb-kernel holes` displays
  a program's obligations. `Document.lean` reads a text in the
  authoring profile of the syntaxes of [RFC9804], its bare and quoted
  atoms, holes and comments, as a source document, S-expressions decorated
  with the comment lines and empty lines around them
  (`Geb.Kernel.Document.readDoc`), spells each atom from its bytes
  (`Geb.Kernel.Document.spell`), proves that reading a document printed at
  any layout gives it back (`Geb.Kernel.Document.readDoc_print`), and
  formats text idempotently (`Geb.Kernel.Document.format`), which the
  executable `geb-fmt` applies to files. `Strict.lean` writes an
  S-expression in the canonical encoding of [RFC9804]
  (`Geb.Kernel.Document.canonOf`), which reads back to it
  (`Geb.Kernel.Document.readDoc_canonOf`), writes a document in strict form,
  its decorations as annotation forms, and reads it back from its canonical
  encoding (`Geb.Kernel.Document.readStrictDoc_printCanonDoc`) or from the
  basic transport encoding (`Geb.Kernel.Document.readBasic`), and writes it in
  the advanced encoding as ASCII (`Geb.Kernel.Document.printAdvancedDoc`),
  from which it reads back
  (`Geb.Kernel.Document.readStrictDoc_printAdvancedDoc`), each with a
  header. `Durable.lean` reads a document's profile, the versions of its
  syntax, of the schema of its notes and of its prose, rejecting one this
  host does not read or that requires a field it does not read, as the
  `crit` parameters of [RFC9052] and [RFC7515] do, and keeping its
  optional fields (`Geb.Kernel.Document.Profile.parse`); it reads the
  notes of a document, of examples, links and unknown fields, each with the
  path of the declaration it documents (`Geb.Kernel.Document.notesOf`),
  erases them before compiling (`Geb.Kernel.Document.erasedText`), and
  proves that a document with its profile reads back from its canonical
  and advanced encodings
  (`Geb.Kernel.Document.readStrictDurable_printCanonDurable`,
  `Geb.Kernel.Document.readStrictDurable_printAdvancedDurable`).
  `Markup.lean` reads the prose of each block of a document's comments as
  the recorded subset of Verso's markup, of paragraphs and code blocks
  holding text, code and the roles `name`, `geb`, `cite` and `lit`
  (`Geb.Kernel.Markup.parseProse`), and checks that each reference in the
  comments and in the notes' links resolves, a Geb definition from the
  comment's modules as a name resolves in Lean's namespaces
  (`Geb.Kernel.Markup.check`); `MarkupVerso.lean` reads a text with
  Verso's parser in Lean's core in the subset's terms
  (`Geb.Kernel.Markup.versoBlocks`), against which the tests and the
  executable `geb-doc`, run over every manifest by
  `scripts/bootstrap.sh check`, compare the subset's reading.
  The [first authoring development](../manual/GebManual/Authoring.lean)
  combines these documents with the proof-source reader and script
  runner written in Geb (`bootstrap/authoring.geb`). Version 5 reads
  internal formulas and every connective, with logical scripts in
  `bootstrap/formula.geb` composing the existing checked rules. The
  [logical development](../examples/authoring/Logic.proofs.geb) transports
  existential witnesses and has a recorded certificate and canonical
  document; formula proofs support cache reuse, goal display and replay.
  Version 6 adds the scripts by which a formula's proof reduces a
  hypothesis (`reduce-hypothesis`), proves a goal that has a hypothesis's
  normal form (`matches`) or any goal from a hypothesis whose normal form
  is falsity (`absurd`), and cites an earlier theorem as a hypothesis
  (`obtain`); `scripts/tests/test-proof-formulas.sh` exercises them.
  Version 7 adds statements over the datatype language, `(typed …)`: the
  terms of a theorem's statement are a definition that the compiler types
  and erases after the program's sources, and the statement is read from
  that definition's erasure, a binder naming the hypothesis that its
  variable is a member of its datatype. The documents of `library/` state
  the library's theorems over its datatypes, and
  `scripts/tests/test-proof-typed.sh` exercises the form.
  Version 8 adds the case analysis of a member of a datatype,
  `(member-cases h x LEMMA (FIELD …) SCRIPT …)`, which proves a goal under
  the hypothesis of membership at each constructor of the datatype, by the
  tactic `Tactics.byMemberCases` of `bootstrap/free-topos/tactics.geb`;
  `library/Members.proofs.geb` proves theorems about the members of the
  library's datatypes by it, and `scripts/tests/test-proof-members.sh`
  exercises the form.
  Version 9 adds `(machine FUEL RULE…)`. The Lean and Geb
  `Tactics.byMachine` tactics check the join of two environment-machine
  steps. The script can keep definitions folded and rewrite by named
  hypotheses and theorems.
  Version 10 adds `(literals)`. The Lean and Geb `Tactics.byLiterals`
  tactics evaluate closed arithmetic inside a term. The certificate records
  the proved bit equations before the first literal step.
  Version 11 adds `(lazy FUEL RULE…)`. The Lean and Geb `Tactics.byLazy`
  tactics reduce each side lazily, as `lazyNf` of
  `GebTests/Prototypes/FreeTopos/DatatypeApply.lean` does: a side's weak
  head normal form blocked on the datum of a fold has the datum's equation
  with its closed normal form cut in as a hypothesis, so that the fold
  selects its case before the cases are reduced, and the reduction resumes
  from that form; `GebTests/Prototypes/FreeTopos/Lazy.lean` tests it.
  Version 12 adds `(member-cases (h h₁ …) x LEMMA (FIELD …) SCRIPT …)`.
  Each constructor branch can use the selected hypotheses about `x` at
  that constructor. `library/Optional.proofs.geb` uses this form to
  rebuild an option with the value returned by `Optional.orElse`.
  The executable
  `geb-author` compiles manifest programs, checks tree-valued examples,
  proves theorems about a program's definitions, in a context of variables
  and under hypotheses, by scripts composing the tactics written in Geb,
  replays their saved certificates, and converts program and proof
  documents among the authoring, canonical and advanced spellings; it also
  reads basic transport encoding. Version 2 of the proof document states
  theorems also over the internal language, in object variables, with
  rules at objects and the tactics of trees, coproducts and the rewriting
  under a test, and names by `(import PATH)` the documents whose theorems
  it cites, which the host resolves into one development, and by
  `(program NAME)` the program it is proved against where the command gives
  no manifest, the manifest of that program name in its directory or the
  nearest above; a rejected development is reported at the theorem
  concerned. The documents under
  `bootstrap/proofs/` state and prove in it the lemmas of trees of
  `GebTests/Prototypes/FreeTopos/TreeCases.lean`, and
  `scripts/tests/test-proof-scripts.sh` proves and replays them.
  `GebHost/Authoring.lean` shares those operations
  with the manual's checked source inclusion (`GebManual.Geb`). The
  [example](../examples/authoring/Pair.geb), its proof source and manifest
  have a reproducible record of elaborated definitions, canonical source
  documents, checked image, certificate and pinned inputs under
  `examples/authoring/record/`, regenerated and checked by
  `scripts/authoring.sh`. Version 3 of the proof document reads truth and
  implication among the internal language's terms, the connectives of
  `bootstrap/free-topos/logic.geb` defined after the program's definitions,
  whose rules begin a development's certificate, and adds the script forms
  `tree-induction`, `child-hypotheses`, `instances`, `assume`,
  `modus-ponens` and `revert-cases`: the induction on trees with the
  hypothesis at each child, the instances of hypotheses, and the
  introduction and elimination of implications, by which the Lean deducers
  prove weakening and substitution; and the script forms `first` and
  `bits-cases`: the alternative of two scripts and the case analysis of a
  bitstring to a number of bits, by which one script proves the cases of a
  label's bits, or the scripts of the labels listed. It reads besides
  `(abbreviation NAME ITEM…)`, by which a document names the types, terms,
  rules and scripts it repeats; the form `(normal DEPTH RULE…)` after a
  theorem's script, the normal form of the companion by which a rule citing
  the theorem rewrites; rules `(folded NAME…)` that keep definitions
  folded; and the script forms `with-rules`, `fold-uniqueness`,
  `tree-fold-uniqueness`, `instance`, `have`, `congruence`, `holds`,
  `reduced`, `succ-pred`, `test-cases`, `mask-hypotheses` and
  `auto-conditions`: the rules of a script, the uniqueness of a fold with
  premises that scripts prove, the instance of a theorem that equates
  functions, hypotheses cut in from a theorem, from the congruence of a
  hypothesis and from an equation with a truth, reduction before a script,
  and the searches that split the values of tests, rewrite under masks by
  hypotheses and split the variables conditionals are stuck on. A hole,
  `?NAME`, stands where a script stands and proves nothing: a document
  with one has no certificate, and each hole, as each innermost step of a
  script that does not prove its theorem, is reported where it is written
  with its goal, a statement of the internal language in the names the
  script has there, the theorems after it proved under its theorem.
  Failed `normalize` and `reduce` steps distinguish a reached reduction
  budget from unequal completed results; other search steps keep their
  ordinary failure reports. With
  `--cache DIRECTORY`, `prove` and `check` resume a development from the
  cache an earlier run left there: a theorem whose statement and script
  the cache has, proved, is taken as it stands after unchanged statements
  with unchanged transitive definition dependencies, and elsewhere its
  cached derivation is checked,
  the entries it cites renumbered by the theorems' names, so that a
  search is made only for a theorem that changed.
  The cache retains the globals and closes each item's references, including
  terms introduced by cited statements, under definition bodies. Comparison
  transports references before comparing definitions; reuse transports the
  saved dependency set as well. `scripts/tests/test-proof-cache.sh` exercises
  unrelated edits, moved definitions and changed transitive dependencies. The
  documents `weakening-lemmas.proofs.geb`, `weakening.proofs.geb`,
  `substitution.proofs.geb` and `expansion.proofs.geb` under
  `bootstrap/proofs/` state and prove with
  them the developments of `GebTests/Prototypes/FreeTopos/Weakening.lean`,
  `Substitution.lean` and `Expansion.lean`, the last about the program of
  `bootstrap/kernel-forms.manifest`, whose module
  `bootstrap/proofs/kernel-forms.geb` defines the predicates of the
  kernel's forms. The documents `normalization-base.proofs.geb`,
  `normalization-const.proofs.geb`, `normalization-rel.proofs.geb` and
  `normalization.proofs.geb`, each importing the one before it and the
  first the lemmas of weakening, state and prove the developments of
  `NormalizationBase.lean`, `NormalizationConst.lean`,
  `NormalizationRel.lean` and `Normalization.lean`, the fundamental lemma
  of the evaluator, about the program of `bootstrap/normalization.manifest`.
  The document `datatype-atom.proofs.geb`, importing
  `normalization-rel.proofs.geb`, states the soundness of the datatype
  language's typing at a source form, with the relation at the datatype
  language's types, and proves it at an atom, the development of
  `DatatypeBase.lean`, about the program of
  `bootstrap/datatype-soundness.manifest`. Its successor,
  `datatype-list.proofs.geb`, proves the cases of `DatatypeList.lean`
  for quotation, the empty list, list construction, pairing, both
  projections, the conditional and binding. Its successor,
  `datatype-apply.proofs.geb`, proves the soundness at the application
  of a head that no keyword names to further elements, the development
  of `DatatypeApply.lean`, with the equations of the expansion, the
  typing, the erasure and the reader at such a list as hypotheses. Its
  successor, `datatype-stages.proofs.geb`, proves those equations, the
  expansion's fold and the erasure's each stated by a definition that
  names its step, and the soundness at such a list without them as
  hypotheses. Its successor, `datatype-lam.proofs.geb`, proves the
  soundness at an abstraction, the developments of `DatatypeApp.lean` and
  `DatatypeLam.lean`: it declares the soundness at an expanded form,
  proves it at an abstraction over one binder and at the abstractions
  over each binder of a list in turn, and proves from it the soundness
  at a source form. Its successor, `datatype-assembly.proofs.geb`, proves
  the developments of `DatatypeAssembly.lean`: the expansion of a list,
  where it is present, is a list or the checked node of a case analysis
  or of a structural recursion, and the soundness at an application
  gives the soundness at a list headed by an atom that no keyword names
  and at a list headed by a list. `datatype-data.proofs.geb` imports
  the assembly document and proves the development of
  `DatatypeData.lean`: a value related at a datatype is related at the
  type of trees, and the soundness at a term gives the soundness at the
  representation of the term, which the erasure writes as the list of
  the term alone. `datatype-datum.proofs.geb` imports that document and
  proves the developments of `DatatypeDatum.lean`: the typing's form of a
  source form is the form, the erasure and the expansion of numeral
  abbreviations fix a source form at which the typing's test of a datum
  holds, a member's quotation is related at the datatype a form names,
  and the soundness at a datum. `datatype-folds.proofs.geb` also imports
  the assembly
  document and derives soundness at the five fold and list constants of
  `DatatypeFolds.lean` from their logical relations and soundness at an
  application spine. `datatype-lists.proofs.geb` imports the
  representation and folds documents and proves the development of
  `DatatypeLists.lean`: the typing gives no type to a list headed by a
  keyword whose further elements are fewer or more than the keyword's
  form takes, so that the soundness at such a list holds of
  contradictory hypotheses, and the soundness at every list follows from
  that at its elements, at their children and at the lists headed by
  `datum`, `decode`, `case` and `cata`, the label of the list's head and
  the keyword that names an atom decided.
  `datatype-sound.proofs.geb` imports the list document. Its theorem
  `every-tree-sound` proves soundness at every tree under the four keyword
  hypotheses of `DatatypeSound.lean`, by induction on the tree with
  soundness at its children in the induction motive.
  `datatype-decode.proofs.geb` imports the representation
  document and proves the decoding lemmas of `DatatypeDecode.lean`, including
  convergence of the recognizer conditional and typing of its operands.
  `decode-case.proofs.geb` imports the decoding and datum documents and
  proves soundness at `(decode D t f c)` from soundness at its tree,
  function and default.
  `datatype-case.proofs.geb` imports that document and the folds
  document and proves the development of `DatatypeCase.lean`: a
  constructor's test holds at the constructor's label alone, the
  constructor a clause names passes its test where some constructor of
  its label does, and the bindings the erasure writes of a clause's
  variables, to the heads of the scrutinee's children remaining, converge
  to a value related at the type the typing's walk of the variables
  gives, by induction on the variables, given the soundness of the
  clause's body at every context.
  The document `datatype-den.proofs.geb` imports it and proves the denotation rules
  of `DatatypeRecognizer.lean` for the generator's variables, numerals,
  lists, primitive applications, binding and conditional.
  `datatype-walk.proofs.geb` imports that document and
  `datatype-case-sound.proofs.geb` for the `datatype-walk` development of
  `DatatypeRecognizer.lean`. The writer's test of each field denotes a bit
  true exactly where the typing's walk accepts the field, and the right fold
  of the test of the remaining children, after the removal of those the
  fields account for, denotes a bit true exactly where the walk's end holds.
  `datatype-recognizer.proofs.geb` imports the walk document for the
  `recognizerDev` development of `DatatypeRecognizer.lean`. The writer's test
  of a datatype's constructors denotes a bit true exactly where one of the
  constructors of the datatype's marker passes the typing's test, the
  constructors having at most one of each label; the fold of a function whose
  steps converge converges to the function's quotation; and the writer's list
  of the bits of the closure denotes the quotations of the tree's memberships.
  `datatype-recognizer-fold.proofs.geb` imports the recognizer document for
  the `recognizerFoldDev` development. The writer's step denotes a function
  whose fold converges at every tree to the quotation of the tree's bits; the
  recognizer's abstraction denotes a function converging to the bit at the
  closure's first datatype; the closure begins with the datatype it is taken
  of; and a datatype's recognizer, where the writer gives one, defines its name
  over an abstraction converging to a bit true exactly at the datatype's
  members.
  `datatype-constructor.proofs.geb` imports the recognizer-fold document
  for the `constructorDev` development. The atom of a constructor's field
  bound in the scope denotes the value the environment holds at its index,
  and the writer's list of a constructor's fields, typed at the list of
  trees, denotes the list of the quotations of trees of which the walk of the
  marker's fields holds.
  `datatype-constructor-body.proofs.geb` imports that document for the
  `constructorBodyDev` development: the node of a constructor's position
  over the fields' values, coerced to the datatype and typed, denotes the
  quotation of a member of the datatype, which the relation relates to the
  coercion's type.
  `datatype-constructor-lam.proofs.geb` imports the body document for the
  `constructorLamDev` development: the writer's abstraction over one binder,
  an atom that no keyword of the erasure names, erases to the abstraction of
  the annotation's erasure over the body's, its body resolves where it does,
  and it denotes the closure of its environment over the body's resolved
  term.
  `datatype-constructor-nest.proofs.geb` imports the lam document for the
  `constructorNestDev` development: the soundness at the abstractions over a
  list of binders follows from that at the form they bind, and the definition
  the expansion writes for a constructor, with or without a variable field,
  is sound.
  `datatype-program.proofs.geb` imports the tree lemmas and proves the
  runs of `Typing.checkAll` from `DatatypeProgram.lean`. Runs compose over
  concatenation, a run over the program's markers appends them in order,
  and a run from a rejection preserves the environment and the rejected name.
  `datatype-program-read.proofs.geb` imports that document and
  `normalization-base.proofs.geb` for the `datatype-program-read` development
  of `DatatypeProgramRuns.lean`.
  The reader and typing steps give the changes to their states at a definition,
  a type abbreviation and a numeral abbreviation. Both runs preserve failure.
  `datatype-program-expand.proofs.geb` imports the read document for the
  `datatype-program-expand` development. The expansion's step at a definition
  or a function expands the body under the declarations and writes the
  definition; at a type abbreviation it adds the alias to the declarations, and
  at a numeral abbreviation it writes the form unchanged; its run preserves
  failure.
  `datatype-program-prefix.proofs.geb` imports the expansion document for the
  `datatype-program-prefix` development: a run of the reader, the typing or the
  expansion that ends without failure began without it, concatenation is
  associative, and the reversal of a list with a form after it is the form
  before the list's reversal.
  `datatype-program-out-step.proofs.geb` imports the prefix document for the
  `datatype-program-out-step` development: where the expansion's step from a
  state with no forms written has not failed, the step from that state with
  forms written ends in the same declarations with the same forms written
  before the forms written at the start, and where it has failed, so has the
  other.
  `datatype-program-out.proofs.geb` imports the out-step document for the
  `datatype-program-out` development: the expansion's runs from a state with
  forms written and from the state with none both fail or neither, and where
  they do not, the former's forms are the latter's before the forms written;
  with one form written, the former's forms reversed are the form before the
  latter's.
  `datatype-program-lists.proofs.geb` imports `datatype-atom.proofs.geb` for
  the `datatype-program-lists` development: a name with no index among names
  has the list's length as its index among them with the name after them, a
  name with an index keeps it in the list before further names, and a list's
  element at its length is that after it.
  `datatype-program-lookup.proofs.geb` imports the lists document and the
  read document for the `datatype-program-lookup` development: a name with no
  type among definitions' types has its type among them with it after them,
  a name with a type keeps it before further types, and the terms of the
  state the reader's run ends in are the state's before further ones.
  `datatype-program-inv.proofs.geb` imports the lookup document for the
  `datatype-program-inv` development: the reader's names with a name that is
  not reserved after them are names of definitions, and the definitions'
  relation to the typing environment extends by a definition whose term
  converges to a value related at its type.
  `datatype-program-kernel.proofs.geb` imports
  `normalization-base.proofs.geb` for the `datatype-program-kernel`
  development: the kernel check's run over a concatenation is its run over the
  second list from the state its run over the first leaves, a run that ends
  without failure began without it, and where the check accepts a program's
  terms, a term among them has a type given those before it.
  `datatype-program-plain.proofs.geb` imports
  `normalization-base.proofs.geb` for the `datatype-program-plain`
  development: a run of the test of the definitions' bodies that ends without
  failure began without it, and the body of a definition the expansion's step
  writes at a form that is no template's instance and declares no datatype is
  a source form at the numeral abbreviations.
  `datatype-clauses.proofs.geb` imports the case document and proves the
  development of `DatatypeClauses.lean`: the erasure of a clause
  converges to a value related at the clause's type where the scrutinee
  passes the test of the clause's constructor, the erasure keeps the
  parts of a clause's metadata that the typing reads, and the chain of
  conditionals the erasure writes of a case analysis's clauses converges
  to a value related at the clauses' type, by induction on the clauses,
  given the soundness of the clauses' bodies; and a member of a datatype
  passes the test of one of the constructors of the datatype's marker.
  `datatype-case-sound.proofs.geb` imports the clauses document and proves
  the development of `DatatypeCaseSound.lean`: where the expansion's parts
  of a case analysis's clauses are present, each clause has two elements
  and the metadata have the shape the expansion writes; the soundness at
  expanded forms holds at the typing's node of a case analysis, the
  scrutinee bound once around the chain of the clauses, given that at the
  scrutinee and at each body; and the soundness holds at every list the
  keyword of case analyses heads, given that at the list's elements and
  at their children, a list of fewer elements than a case analysis has
  being read as an application of the keyword's atom.
  `datatype-cata.proofs.geb` imports the case-sound document and proves
  the development of `DatatypeCata.lean`: the typing of a structural
  recursion's clause and the erasure's bindings of its variables are
  right folds over the clause's entries, each a variable and a flag
  whether it binds suspended results, and the bindings converge to a value
  related at the type the typing's walk of the entries gives, by induction
  on the entries, given the soundness of the clause's body at every
  context.
  `datatype-cata-clauses.proofs.geb` imports that document and proves the
  development of `DatatypeCataClauses.lean`: the erasure of a structural
  recursion's clause, which binds the split of the suspended results and
  the children remaining around the walk of the clause's fields,
  converges to a value related at the clause's type; the walk is absent
  where the body's typing is, and admits every entry's variable as a
  binder.
  `datatype-cata-chain.proofs.geb` imports the clauses document and
  proves the development of `DatatypeCataChain.lean`: the erasure fixes
  the entries of a clause's metadata, so that it keeps the parts the
  typing and the erasure read, and the chain of a structural recursion's
  clauses converges to a value related at the clauses' type, the test of
  the node converging at the third entry of the clauses' environment.
  `datatype-cata-sound.proofs.geb` imports the chain document and proves
  the development of `DatatypeCataSound.lean`: the kernel's fold of trees
  whose step sees the node converges at every tree to a suspended result
  related at the tree, where the step's value at a node is so related
  given results related at its children; and the erasure of a structural
  recursion, where the reader resolves it, resolves to the kernel's term
  of its parts' resolutions.
  `datatype-cata-core.proofs.geb` imports that document and proves the
  development of `DatatypeCataCore.lean`: the typing's node of a
  structural recursion is typed at its result type where its clauses
  are, its erasure is the kernel's fold applied to the unit, and the fold
  converges to a value related at the result type, given the soundness at
  the scrutinee and at each body and the shape the expansion writes of the
  clauses' metadata.
  `datatype-cata-src.proofs.geb` imports the core document and proves the
  development of `DatatypeCataSrc.lean`: where the expansion's parts of a
  structural recursion's clauses are present, the metadata have the shape
  the expansion writes, each entry's flag a numeral's atom; and the
  soundness holds at every list the keyword of structural recursions
  heads, given that at the list's elements and at their children.
  `datatype-closed.proofs.geb` imports `datatype-sound.proofs.geb` and
  `datatype-cata-src.proofs.geb` and proves the development of
  `DatatypeClosed.lean`: the soundness at every list headed by the keyword
  of a datum or of a decoding, at every number of further elements, given
  that at the further elements; and the soundness at every tree without
  hypotheses, those of `every-tree-sound` discharged.
  `datatype-program-empty.proofs.geb` imports `datatype-closed.proofs.geb`,
  `datatype-constructor-nest.proofs.geb` and the program documents
  `datatype-program-out.proofs.geb`, `datatype-program-inv.proofs.geb`,
  `datatype-program-kernel.proofs.geb` and
  `datatype-program-plain.proofs.geb`, and begins the chain of the
  `datatype-program-*` documents, each importing its predecessor, that
  proves the developments of `programSoundGroups` in
  `DatatypeProgramSound.lean`: the invariant's parts at the states the
  passes over a program's forms begin in and under the passes' steps; the
  steps at the forms that write a definition, a type or a numeral
  abbreviation, at a template's instance, and at a datatype's declaration,
  its node, its marker and its constructors' definitions; and the kinds of
  forms and the induction on the forms. `datatype-program-sound.proofs.geb`
  proves the soundness of a whole program, and
  `datatype-program-closed.proofs.geb` states it as one formula without
  hypotheses.
  `scripts/proofs.sh` proves and replays them all, and
  `slow-checks.yml` runs it. Statements over the datatype language's
  datatypes remain to be exposed.
  `scripts/preserve.py` records any manifest-based development through those
  commands. Each record holds original and canonical source documents,
  checked core, compiler artifacts, Geb tooling sources and host identities.
  A proof record also retains the proof document and its imports, the proof
  runner and the replayed certificate.
  Records are immutable; integrity verification runs without a compiler,
  while checking recompiles archived sources and replays saved certificates
  without proof search. Comparison with current sources reports document
  changes separately from changes of core or rejected proofs. The layered
  development `examples/roundtrip/` and its retained record are exercised by
  `scripts/tests/test-preservation.sh`. `geb-kernel sources` supplies the
  manifest's ordered relative source paths through the existing parser.
  `preserve.py migrate-proof-v2 OLD NEW` migrates a record's proof source
  from version 1 to 2, preserving its decorated document except for the
  version atom and replaying the same certificate payload under both
  versions. It publishes a new record with unchanged compiled meaning
  and a receipt identifying the predecessor. The migration fixture checks
  relocation, retained annotations, insufficient search budgets and
  rejection without partial output.
  In `examples/value-migration/`, the client saves a constructor of
  `Signal.Light` in an envelope identifying its datatype and encoding
  version. Two pinned revisions exchange the constructor tags.
  `scripts/tests/test-value-migration.sh` checks the transported envelope
  theorem and each client's output on the original and migrated values.
  The client template saves `Settings.Order` in the envelope of the shared
  library's module `Saved` (`library/Saved.geb`) by the requests of
  `Requests`, and `examples/client-upgrade/` keeps its previous revision, with
  the library at the revision it pins, and the setting that revision saved.
  `scripts/tests/test-client-upgrade.sh` upgrades that revision to the
  template and library of the checkout, migrates the setting by
  `Upgrade.migrate`, and compares the records' documents, the definitions'
  content identifiers and the two clients' output.
  The VS Code extension under `editors/vscode/` selects a development by its
  manifest in workspace settings and invokes compilation, proof search,
  replay, kernel-hole reporting and preservation through the host commands.
  The selected program is remembered; process tasks display the commands'
  output and retain their exit status. The integration fixture uses a
  separate workspace folder and checks saving edited buffers, imported
  proofs, located errors, failed search, certificate reuse, immutable
  records and open obligations.
  `GebHost/Navigation.lean` derives declaration locations and documentation
  from those source documents, using the module elaborator and binder-aware
  renamer for references. `geb-author navigation` accepts editor snapshots
  without saving or compiling them; the VS Code extension supplies
  definition navigation, documentation hover, document outlines and symbol
  lookup across the selected program, including local bindings and imported
  proof documents. Completion respects binding scopes, proof branches,
  module visibility and the authoring profile's spelling of names.
  Editor recovery exposes readable prefixes without changing compiler input;
  outlines label entries retained from the previous successful parse.
  `GebHost/Editor.lean` supplies buffer formatting and structured kernel
  obligations through the existing formatter and hole checker. The extension
  formats unsaved buffers in one undoable edit and displays each obligation's
  expected type, context and navigable source occurrences. These services
  translate byte spans to editor positions and discard stale results.
  `Blake3.lean` computes the hash BLAKE3 [OConnorAumassonNevesWilcoxOHearn2020]
  (`Geb.Blake3.hash`), and `Blake3Accelerate.lean` runs it in place of a
  hash of lists of trees at the leaves of bytes, and the given hash
  elsewhere (`Geb.Blake3.Accelerate.hashRun`), equal to the given hash
  where that agrees with it at the leaves of every list of bytes
  (`Geb.Blake3.Accelerate.hashRun_eq`), with the function that runs both
  and compares them (`Geb.Blake3.Accelerate.hashRunShadow`).
  `Identity.lean` identifies a definition by the
  CIDv1 [RatajBerjon2026] of its payload, the canonical encoding of its
  body with its references replaced by positions among the CIDs it
  imports (`Geb.Kernel.Identity.payloadOf`), computes the payloads of a
  bundle (`Geb.Kernel.Identity.migrate`) and links payloads back into a
  bundle (`Geb.Kernel.Identity.link`), and proves that migrating a linked
  bundle gives its payloads back (`Geb.Kernel.Identity.migrate_link`).
  `Annotation.lean` keys annotations by a definition and a vertex of its
  term, proves that the migration moves no vertex
  (`Geb.Kernel.Identity.migrate_shape`) so that a table re-keyed by
  identifiers (`Geb.Kernel.Identity.rekey`) addresses the same nodes
  (`Geb.Kernel.Identity.valid_rekey`), and keeps names as such annotations
  (`Geb.Kernel.Identity.nameNotes`).
  `SourceAnnotation.lean` reads kernel declarations beside their complete
  source document and derives a relation from source occurrences to core
  vertices (`Geb.Kernel.SourceAnnotation.annotate`). Binder spellings address
  lambda vertices, including those introduced by `let`; comments at an
  occurrence are read from the retained document, and trivia without a core
  address is reported separately. Re-keying by definition CID preserves the
  source occurrences and their multiplicity, with valid core addresses proved
  by `valid_rekeyed`. Canonical records retain the exact named core and
  correspondence beside the source, with the retraction `read_write`; reading
  recomputes the correspondence and rejects a stale header. The host commands
  `geb-kernel annotations SOURCE OUTPUT` and `check-annotations RECORD` also
  check the definitions' types. The pass handles kernel declarations; tracing
  module and datatype elaboration remains separate. Tested in
  `GebTests/Prototypes/Kernel/SourceAnnotation.lean` and
  `scripts/tests/test-source-annotations.sh`.
  `Modules.lean` elaborates a program's modules before it is read
  (`Geb.Kernel.expandModules`): declarations under qualified names, imports
  and export lists, and modules with parameters instantiated at their
  imports, every name of a body renamed to what it denotes
  (`Geb.Kernel.rename`), recording the program's tree of modules
  (`Geb.Kernel.elabTree`). A definition, a function and a datatype take
  type parameters of their own, `(defn (f A …) …)`, supplied at each use,
  which denotes an instance: the declaration with each parameter a type
  abbreviation of its argument, written before the declaration that
  first uses it and named by the S-expression of its use
  (`Geb.Kernel.instName`), and elaborated once at opaque arguments where
  it is declared (`Geb.Kernel.elabDecl`). A named telescope,
  `(parameter (m I))` for an interface `(interface I entries…)`, stands
  for the interface's entries with each bound name written `m.x`
  (`Geb.Kernel.expandTelescopes`), supplied by an import as a list of the
  entries' arguments or by the name of the importer's own
  (`Geb.Kernel.telescopeArgs`); a certificate `(parameter (h P))` is
  supplied by the name of a theorem, and each import of a module with
  parameters records its instance with its certificates
  (`Geb.Kernel.instancesOf`), at which a proof document of version 13
  proves the module's theorems and checks the certificates' obligations.
  The same pass expands
  sequential typed bindings
  (`let*`) and guarded clauses ending in `else` (`cond`) to nested `let`
  and `if` forms, preserving each binding's scope and leaving quoted data
  unchanged (`Geb.Kernel.letChain`, `Geb.Kernel.condChain`).
  `Chains.lean` converts a source document the other way
  (`Geb.Kernel.Document.Doc.chains`): where the elaboration gives a term,
  a sequence of nested `let` forms becomes one `let*` and a sequence of
  nested conditionals one `cond`, each comment line kept before the binding
  or the clause that the form after it becomes; `geb-fmt --chains` applies
  it to files.
  `ModuleIdentity.lean` identifies each module by
  the CID of its members' and exports' identifiers
  (`Geb.Kernel.Identity.moduleCids`). `Printer.lean` writes a bundle in the
  readable syntax (`Geb.Kernel.printProgram`), printing nothing for a term
  that is not well formed or names of definitions that would not read
  back, which the reader retracts without hypotheses on terms
  (`Geb.Kernel.resolve_of_printTerm?`) and bundles
  (`Geb.Kernel.readForms_printProgram`).
  Tested in
  `GebTests/Prototypes/Kernel.lean`,
  `GebTests/Prototypes/Kernel/Document.lean`,
  `GebTests/Prototypes/Kernel/Chains.lean`,
  `GebTests/Prototypes/Kernel/Strict.lean`,
  `GebTests/Prototypes/Kernel/Identity.lean`,
  `GebTests/Prototypes/Kernel/Modules.lean` and
  `GebTests/Prototypes/Kernel/Printer.lean`. The
  [Bootstrap chapter](../manual/GebManual/Bootstrap.lean) § Authoring
  across bootstrap revisions describes document preservation, migration
  contracts, the remaining hole interface and synthesis.
  The Geb-written
  stage 0 is under `bootstrap/`, in the kernel's syntax, each source a module
  named after its file with an export list and the imports of the modules
  it uses, and `Lists` a module of list functions whose parameter is the
  element type: `prelude.geb`
  names the kernel's labels and primitives by numeral abbreviations and
  holds list and digit utilities, `serialize.geb` writes a tree's image,
  `reader.geb` reads a program's text, in the authoring profile, into its
  bundle as the seed does,
  `check.geb` is the kernel's type checker, `datatype.geb` expands the
  forms of the datatype language (datatypes, case analysis, structural
  recursion, functions with result types, representation, decoding and
  data) into kernel forms. Patterns repeat `&` at a remaining-children
  field; `_` contributes no binding or forced recursive result, while named
  fields retain their bindings even when unused. Module elaboration renames
  source binders with a private `%%` prefix, distinct from generated
  temporaries, primitives and recognizers;
  the seed and both compilers reject `%` names in source outside quotations
  and datums. `recognize.geb` writes the recognizers of the
  datatypes a program decodes, finding them among the atoms of the
  program's forms that end with `.member`, which one traversal
  collects, and `compile.geb`
  composes them into the stage-0 compiler from source to image, rejecting
  ill-typed programs. `GebTests/Prototypes/Stage0.lean` compares the
  serializer with `Geb.Kernel.writeImage`, the checker with the seed's, and
  the compiler with the seed on the kernel's examples, runs programs in
  the datatype language compiled by the compiler, decoding included.
  The serializer uses data accumulators for digit reversal, the
  preorder traversal and byte packing, so their call depth does not grow
  with the lengths of the lists. A fold counts the nodes to bound the
  traversal; that fold still follows the tree's depth.
  `GebTests/Prototypes/Serializer.lean` compares its images with the
  seed's and reads them back at byte and label-length boundaries, on a
  wide tree, a long label and a nested tree, in Lean's interpreter.
  `bootstrap/subst.geb` is the traversal of kernel terms with weakening
  and substitution, as `Subst.lean` defines them, and `bootstrap/eval.geb`
  the evaluator of kernel terms, as `Eval.lean` defines it, compared with
  it at examples in `GebTests/Prototypes/Kernel/Eval.lean`.
  `GebTests/Prototypes/CheckMirror.lean` proves the Lean the bootstrap
  compiler emits from the program of the kernel's checker and evaluator,
  `bootstrap/lean/GebMirror/Kernel.lean`, equal to `Geb.Kernel.infer` at
  every term, `GebTests/Prototypes/EvalMirror.lean` its evaluator equal to
  `Geb.Kernel.Eval.eval` at every level of fuel, environment and term, and
  `GebTests/Prototypes/ProgramCommand.lean` declares a
  program's loading from its definitions, which a term gives (the command
  `geb_program`): `GebTests/Prototypes/FreeTopos/Agreement/Load.lean`
  gives the metalogic's as the stage-0 compiler's front end reads them
  from its sources, and
  `GebTests/Prototypes/FreeTopos/Certified/DatatypeLoad.lean` those of the
  program of the datatype language's soundness as its image holds them.
  `bootstrap/blake3.geb` computes BLAKE3 in Geb by arithmetic on natural
  numbers, and `bootstrap/identity.geb` content identity, a definition's
  payload, its CID, the migration, the linker, the names re-keyed by
  identifiers and the identifiers of modules, which
  `GebTests/Prototypes/Kernel/Identity.lean` compares with
  `Geb.Blake3.hash`, `Geb.Kernel.Identity.migrate`,
  `Geb.Kernel.Identity.link` and `Geb.Kernel.Identity.nameNotes`.
  `GebTests/Prototypes/Kernel/Blake3Mirror.lean` proves the hash written
  in Geb, in the Lean the bootstrap compiler emits from
  `bootstrap/blake3.manifest` (`bootstrap/lean/GebMirror/Blake3.lean`),
  equal to `Geb.Blake3.hash` at every list of bytes (`blake3_agrees`),
  its words of 32 bits natural numbers congruent to the host binding's
  modulo `2^32`, and so the function bound to it in that Lean, and the
  function that runs both, equal to it at every argument
  (`blake3_accel`, `blake3_shadow`);
  `GebBench/Prototypes/Kernel/Blake3Mirror.lean` times the three.
  `GebTests/Prototypes/Kernel/SerializeMirror.lean` proves the serializer
  written in Geb, in the Lean the bootstrap compiler emits from its own
  source (`bootstrap/lean/GebBoot.lean`), to write the image
  `Geb.Kernel.writeImage` writes of every tree whose serialization has
  fewer than `2 ^ 64` bits (`image_eq_of_lt`).
  `bootstrap/modules.geb` elaborates modules in the stage-0 compiler, before
  the expansion of the datatype language, and
  `GebTests/Prototypes/Kernel/Modules.lean` compares it with
  `Geb.Kernel.expandModules`, on declarations with type parameters among
  the others; `examples/polymorphic/` is a program whose library layer,
  the shared library under `library/`, declares them and whose
  application layer uses them, which `scripts/tests/test-polymorphic.sh`
  compiles and runs. `bootstrap/printer.geb` prints a bundle in the
  readable syntax, which `GebTests/Prototypes/Kernel/Printer.lean` compares
  with `Geb.Kernel.printProgram`.
  `bootstrap/stage1/datatype.geb` rewrites the expansion in the datatype
  language, checking the datatypes `data` declares, each a type distinct
  from the trees, by the typing of `bootstrap/stage1/typing.geb` before
  erasing them, the typing written with exact datatypes and the lists and
  optional values of `bootstrap/seq.geb`, and `bootstrap/stage1/lean.geb` is a
  backend emitting a Lean module in place of an image. It qualifies runtime
  and definition references from the root and escapes names injectively,
  preventing both capture and quoted-identifier injection. The stage-1 compiler
  they make, built by the stage-0 compiler, is committed as
  `bootstrap/compiler.img`, and the Lean it emits from its own source as
  `bootstrap/lean/GebBoot.lean`, the library `GebBoot` under the executable
  `geb-compile` (`GebCompileMain.lean`), which for a program the compiler
  rejects reports what rejects it, exits with status 1 and leaves its output
  in place (`scripts/tests/test-geb-compile.sh`). The report is a
  diagnostic, `FILE:LINE:COLUMN: error: MESSAGE`, at the declaration, atom
  or parenthesis concerned: `GebHost/Locate.lean` derives the spans of a
  source's S-expressions from the document lexer and finds the declaration
  a name of the flat program denotes, after the compiler has rejected the
  program. `GebHost/Typing.lean` follows failed operands through the
  compiled kernel checker and maps their vertices through the source
  correspondence. Kernel program prefixes, including modules and `defn`,
  report the offending expression and its expected and actual types.
  `GebHost/DatatypeTyping.lean` does so for the typing of the datatype
  language: it follows the form the expansion writes for the definition the
  typing rejects, each node's type the compiled typing's, and reports the
  subterm whose type is not the one its form requires, with the two types
  before their erasure, and each hole with the type required of it and the
  variables bound around it.
  `geb-author suggest MANIFEST BUDGET [DEPTH [PROOFS]]` tries local variables of
  that type and nested applications of visible datatype constructors and
  functions, using one filling for every occurrence of a
  named hole. It reports edits after compiling the complete assignment
  and checking the source examples, and, given a proof document whose
  theorems name the definitions holding the holes, after proving its
  development about the filled program and replaying the certificate
  (`GebHost/Fillings.lean`, `Specification.holds`).
  `scripts/tests/test-fillings.sh` recovers both branches of
  `Optional.orElse`, both constructor results of `Lists.nth` and the call
  `(f x)` in `Lists.map` from the library's examples, and both branches
  of `Optional.orElse` from the theorems of `library/Datatypes.proofs.geb`
  with its examples removed. The downstream
  client's migration example selects the imported call `(contents xs)`.
  Its `Client.run` example selects `(reverse T xs)` in `Client.mirror`,
  including the explicit type argument of the imported generic function.
  The compiler's stages find a name in a trie over the digits of its
  characters (`bootstrap/trie.geb`), which
  `GebTests/Prototypes/Kernel/TrieMirror.lean` proves to satisfy the laws
  of a finite map (`find_empty`, `find_put`): the elaboration of modules
  holds its
  names in tries, and `GebTests/Prototypes/Kernel/ModulesMirror.lean`
  proves its renaming of names to their names in the flat program equal
  to Lean's (`agree_renG`), and
  `GebTests/Prototypes/Kernel/InstancesMirror.lean` its naming of the
  instances of names declared with type parameters (`instName_eq`,
  `expandAbbrs_eq`, `nameUses_eq`), and
  `GebTests/Prototypes/Kernel/StateMirror.lean` its declaration of names,
  reading of exports and emission of forms (`declareAll_mirrors`,
  `exportsOf_eq`, `emitForm_mirrors`), and
  `GebTests/Prototypes/Kernel/DeclMirror.lean` its emission of a
  declaration's forms, its instances of declarations with type
  parameters and its elaboration of declarations without them
  (`emitDecl_mirrors`, `instanceOf_mirrors`, `elabDeclAtom_mirrors`), and
  `GebTests/Prototypes/Kernel/ImportMirror.lean` its reading of imports,
  its renaming of atoms and its expansion of named telescopes
  (`importSpec_eq`, `substAtoms_eq`, `telescopeArgs_eq`,
  `expandTelescopesG_eq`), and
  `GebTests/Prototypes/Kernel/StepMirror.lean` its elaboration of
  exports, of interfaces and, given the elaboration of their forms, of
  modules without parameters (`elabExport_mirrors`,
  `elabInterface_mirrors`, `elabModulePlain_mirrors`), and
  `GebTests/Prototypes/Kernel/ParamMirror.lean` its binding of a
  template's parameters, its instances of templates and the certificates
  an import supplies, and, given the elaboration of a template's forms,
  its instance at opaque arguments (`bindParam_mirrors`,
  `instantiate_mirrors`, `certificates_eq`, `genericOf_eq_encOpt`), and
  `GebTests/Prototypes/Kernel/TemplateMirror.lean`, given the
  elaboration of the forms of the modules they elaborate, its elaboration
  of imports and of modules (`elabImport_mirrors`,
  `elabModule_mirrors`), and
  `GebTests/Prototypes/Kernel/PolyMirror.lean`, given the elaboration
  of their uses, its elaboration of declarations with type parameters
  and so of every declaration (`elabDeclNames_mirrors`,
  `elabDecl_mirrors`), and
  `GebTests/Prototypes/Kernel/ElabMirror.lean` its elaboration of a
  form and of a use of a declaration with type parameters at every
  depth of nesting, by induction on the depth (`elabStep_mirrors`,
  `elabAt_mirrors`), and
  `GebTests/Prototypes/Kernel/ExpandMirror.lean` its elaboration of a
  program's forms and the result it encodes (`moduleCount_eq`,
  `elabForms_mirrors`, `expandModulesTree_eq`, `expandModules_eq`), and
  `GebTests/Prototypes/Kernel/ReaderMirror.lean` proves the reader of
  `bootstrap/reader.geb` equal to Lean's on every text, its lexer and its
  parser alike, and so the reader followed by the elaboration of modules
  (`tokenize_eq`, `readSExps_eq`, `readSExps_plain`, `readExpand_eq`);
  the typing
  and the reading check each form against
  the declarations it mentions (`bootstrap/stage1/expansion.geb`,
  `bootstrap/support.geb`), by the typing's, the reader's and the kernel
  checker's own functions, so that each stage's time is linear in the
  program; `geb-compile agree` compares them with the stages that search
  every declaration (`scripts/tests/test-support.sh`). With a directory of
  kept states (`--cache DIRECTORY`), `GebHost/Layers.lean` compiles a
  manifest's program a layer at a time and keeps the stages' states after
  each layer, to the bundle compiled without it
  (`scripts/tests/test-layers.sh`).
  `geb-compile check` compiles, and writes nothing, a source with
  the sources its nearest manifest lists before it; `geb-author check` does
  so for a source and proves a proof document against the program it names,
  and its diagnostics `editors/efm-langserver/config.yaml` and the VS Code
  task `Geb: check saved file` give an editor. `scripts/bootstrap.sh`
  regenerates both and checks the fixed points: each compiler reproduces its
  own image, and the compiler built from the emitted Lean reproduces the Lean
  and the image. `GebTests/Prototypes/Stage1.lean` checks the stage-1 compiler's
  agreement with the stage-0 compiler. The executable `geb-defs`
  (`GebDefsMain.lean`) writes an image's definitions as S-expressions of
  labels, or with `--identities` their content identifiers, from which
  `scripts/eal/eal.py`, and without a solver the search
  written in Geb, `bootstrap/affine-search.geb`, decide each definition's
  elementary-affine typability, alone and with a decoration per use of a
  definition. The
  [bootstrap chapter](../manual/GebManual/Bootstrap.lean) records the
  kernel's place in the plan. Depends on `Geb.Prototypes.RoseTree.Basic`,
  `Geb.Mathlib.Data.W.Basic`, `Geb.Mathlib.Data.FinEnum`,
  `Geb.Prototypes.RoseTree.Packed` and `Mathlib.Data.Fin.VecNotation`.
- `Geb/Prototypes/Affine/` — elementary-affine decorations of kernel
  programs. `Geb.Affine.check` checks a certificate, a list of instances
  each decorating a definition's term with its depths in boxes and the
  numbers of `!` of its types, against a program: the discipline of
  `scripts/eal/eal.py`, first-order data exempted, a reference using an
  instance before it under boxes of its own. The search with z3 writes
  certificates with `--certificate`, and the search written in Geb
  (`scripts/eal/search.sh`) writes them after its verdicts;
  `scripts/eal/examples.cert` and `scripts/eal/examples-geb.cert` are the
  examples' certificates, which
  `GebTests/Prototypes/Affine/Decoration.lean` checks; the check written
  in Geb, `bootstrap/affine.geb`, agrees with it
  (`GebTests/Prototypes/FreeTopos/Agreement/Affine.lean`). The
  [bootstrap chapter](../manual/GebManual/Bootstrap.lean) records the
  decorations' place in the plan. Depends on
  `Geb.Prototypes.Kernel.Basic`.
- `Geb/Prototypes/GoedelT/` — Gödel's T over rose trees, a variant of
  Gödel's quantifier-free theory T of the primitive recursive functionals
  of finite type [Goedel1958] whose functionals are the kernel's terms;
  its statements are what a proof about kernel programs concludes.
  `Equations.lean`: sequents of equations between kernel terms of every
  type under equational hypotheses, their validity in the kernel's
  denotation (`Geb.GoedelT.Valid`), theorems in a global environment
  (`Geb.GoedelT.Thm.Valid`), and the agreement of a loaded program's
  definitions with its environment (`Geb.GoedelT.Loaded`,
  `Geb.GoedelT.load_loaded`). Such a theorem is proved in the internal
  language of `Geb/Prototypes/FreeTopos/`, about the programs'
  translations, and carried back by the translation's soundness
  (`Geb.FreeTopos.Translation.thm`);
  `GebTests/Prototypes/FreeTopos/TranslationProofs.lean` states theorems
  about the prelude's lists, the labels' addition, the kernel's type
  checker written in Geb and a function by structural recursion over a
  declared datatype as pairs of definitions and proves their
  translations. The
  [bootstrap chapter](../manual/GebManual/Bootstrap.lean) records
  Gödel's T, whose checker the internal language replaced. Depends on
  `Geb.Prototypes.Kernel.Subst` and `Geb.Prototypes.Kernel.Reader`.
- `Geb/Prototypes/LF/` — the logical framework LF [HarperHonsellPlotkin1993]
  in its canonical-forms presentation [HarperLicata2007], the input format of
  the type inhabitation solver Canonical [NormanAvigad2025]. `Syntax.lean`:
  expressions as one rose tree in spine form, with de Bruijn indices, renaming
  and the erasure of types to simple types. `HSubst.lean`: hereditary
  substitution, a fold over the simple type of the reduction of an application
  and a fold over the expression substituted into. `Typing.lean`: the
  formation judgments of signatures, contexts, kinds, types and terms,
  bidirectional and decided by a paramorphism, with the equality of types a
  parameter. `Rewrite.lean`: the extension by rewrite rules on constants
  [CousineauDowek2007], with first-order matching of patterns, instantiation
  by hereditary substitution, η-expansion, normalization to a bound and the
  typing of a rule. `Metatheory/`: the laws of renaming and its commutation
  with hereditary substitution, vacuous substitution, the composition of
  hereditary substitutions, weakening, strengthening, the scoping of judged
  expressions, the invariance of erasure under substitution, the substitution
  theorem [HarperLicata2007], and the identity principles: the η-expansion of
  a variable is an identity for hereditary substitution, and the η-expansion
  of an atomic term checks against the type it synthesizes [WatkinsEtAl2002].
  `Topos/`: a fragment of the internal language of `Geb/Prototypes/FreeTopos/`,
  its natural numbers, lists, rose trees, binary coproducts and the initial
  object among its types, in any number of object variables, which are LF
  variables of `tp`, as a signature, its
  object types, terms in higher-order abstract syntax and derivations, and its
  computation rules as rewrite rules;
  `Topos/Adequacy.lean` encodes the fragment's types and compiled terms as
  canonical LF terms and decodes them, the signature's folds being the
  language's folds, its type operations a table and the language's
  definitions, primitive arrows and object definitions constants of an
  extension of the signature, and `Topos/Complete.lean` proves the
  encoding sound and complete;
  `Topos/Compose.lean` proves the decoding compositional, commuting with
  renaming and hereditary substitution, and `Topos/Telescope.lean` with the
  instantiation of the declarations past the signature;
  `Topos/Proofs.lean` decodes the
  canonical terms of the families of proofs, in contexts of term and proof
  variables, as derivations of the language, and `Topos/ProofsMod.lean` those
  that check modulo the rewrite rules as certificates of the checker with a
  step of conversion, `Topos/ProofCheck.lean` computes
  the checker at the derivations it builds, and `Topos/ProofSound.lean` proves
  the decoding sound: a proof decodes to a derivation the checker accepts as a
  proof of the decoded formula, in the signature and in its extensions by the
  theorems of a development, the unfoldings of definitions and the inductions
  on quotients, in any number of object variables, which
  `Topos/Theorems.lean` declares as constants whose applications decode to the
  language's applications of the theorems, to the language's unfoldings and
  to the language's inductions on quotients;
  `Topos/Development.lean` builds the extension a development determines,
  its table and its declarations, and proves that, where it is formed, the
  decoding of proofs is sound in it.
  Tested in `GebTests/Prototypes/LF.lean`,
  `GebTests/Prototypes/LF/Topos.lean`, `GebTests/Prototypes/LF/Adequacy.lean`,
  `GebTests/Prototypes/LF/Proofs.lean` and
  `GebTests/Prototypes/LF/Development.lean`. The library `GebExperiments`,
  which no module of `Geb` or `GebTests` imports, translates goals
  of the signature and of the signatures of developments to Canonical's
  input and the terms it returns back, and checks them
  (`lake exe lf-canonical`); the [bootstrap
  chapter](../manual/GebManual/Bootstrap.lean) records the measurements and
  the signature's extension by further datatypes.
  Depends on `Geb.Prototypes.RoseTree.Basic`, `Geb.Prototypes.ConcreteSyntax`,
  `Geb.Mathlib.Data.W.Basic` and `Geb.Prototypes.FreeTopos.Internal`.
- `Geb/Prototypes/PartialHorn/` — the logic of partial Horn theories
  [PalmgrenVickers2007] over rose trees, in which the metalogic presents
  the free topos. `Basic.lean` carries signatures and theories, terms as
  rose trees, models whose operations are partial functions with
  propositional domains of definition, sequents and their validity
  (`Geb.PartialHorn.Valid`, `Geb.PartialHorn.IsModel`), and the checker
  `Geb.PartialHorn.check`, a fold over a certificate computing each
  conclusion from its premises' conclusions, sound in every model
  (`Geb.PartialHorn.check_sound`). The compiler computes the substitution of
  no terms as the term itself, without a traversal
  (`Geb.PartialHorn.subst_eq_substFast`), and decides the
  equality of W-trees by comparing the children of two nodes of one shape
  by their indices (`Geb.PartialHorn.instDecidableEq_eq_decEqFast`).
  `Development.lean` checks lists of
  sequents, each certificate citing the sequents before it
  (`Geb.PartialHorn.checkFrom_sound`). `Definitional.lean` extends a
  theory by definitions and unfolds them, with the eliminability and
  non-creativity of [Suppes1957] (`Geb.PartialHorn.eval_expand_unfold`,
  `Geb.PartialHorn.valid_of_valid_extendAll`), so that a development
  checked in an extension is sound for the theory's models
  (`Geb.PartialHorn.checkDevelopment_extendAll_sound`), and
  `WellFormed.lean` decides the well-formedness of a list of definitions
  those statements assume (`Geb.PartialHorn.defnsWF_of_defnsWFb`).
  `Point.lean` gives the one-point model. `Completeness.lean` constructs
  the term
  model of a context under hypotheses [Kawase2024] and proves derivability
  by a certificate equivalent to validity in every model
  (`Geb.PartialHorn.derivable_iff_valid`). `Initial.lean` defines
  homomorphisms preserving defined operations and proves the closed
  term model strictly initial in models of the theory
  (`Geb.PartialHorn.TermModel.existsUnique_hom`). `Shared.lean` checks
  certificates over a store of shared terms
  (`Geb.PartialHorn.checkShared_sound`), and `Share.lean` converts a
  development into one, a conversion whose output is checked rather than
  trusted. Tested through the theory of `Geb/Prototypes/FreeTopos/`.
  Depends on `Geb.Prototypes.RoseTree.Basic`, `Geb.Mathlib.Data.W.Basic`,
  `Geb.Mathlib.Data.FinEnum` and `Mathlib.Data.Part`.
- [FreeLCCC](../Geb/Prototypes/FreeLCCC.lean) — a partial Horn
  presentation of finite limits, finite colimits, local cartesian
  closure, and an NNO, with no additional generators. Slice objects
  are arrows to a base; dependent sum is composition, base change is
  a pullback built from a product and an equalizer, and dependent
  product has evaluation and abstraction with beta and eta equations
  [Seely1984, Section 2.4]. The closed term model is strictly initial
  (`Geb.FreeLCCC.existsUnique_interpretation`), and equality of closed
  term classes is exactly derivable equality
  (`Geb.FreeLCCC.ofTerm_eq_iff`). `Category.lean` constructs the
  underlying category and interpretation functors. `Examples.lean`
  constructs typed zero and successor maps, a dependent product along
  zero, and the NNO identity recursion equation.
  The comparison with ordinary structured categories, the packaging
  of the universal equations as mathlib slice adjunctions, and
  freeness for structure-preserving functors up to natural isomorphism
  are not formalized. The module records the iso-comma argument for
  toposes [ForssellLumsdaineSwan2026, Proposition 1.22] as a route to the
  required coherence theorem. Tested in
  [FreeLCCC tests](../GebTests/Prototypes/FreeLCCC.lean).
- `Geb/Prototypes/FreeTopos/` — the metalogic: the free elementary topos
  with the natural numbers, list and rose-tree objects, presented as the
  initial model of one partial Horn theory. `Theory.lean` states the
  theory (`Geb.FreeTopos.theory`): the operations of a category, as in
  Example 4 of [PalmgrenVickers2007], of an elementary topos as Section
  4.3 of [Goldblatt1984] defines it, with coproducts and coequalizers, and
  of the data objects as initial algebras with their folds. `Model.lean`
  reads a model's operations as functions, and `Category.lean` and
  `Topos.lean` make every model an elementary topos of
  `Geb/Mathlib/CategoryTheory/ElementaryTopos.lean`
  (`Geb.FreeTopos.ToposModel.elementaryTopos`).
  `Arrows.lean`, `Recursion.lean`, `Coproducts.lean`, `Coequalizers.lean`
  and `Classifier.lean` derive, of the values of terms, the structure the
  internal language rests on: the uniqueness of the folds with a
  parameter [EscardoSimpson2025] (`Geb.FreeTopos.natRec_param_unique`),
  distributivity and the strictness of the initial object
  [CarboniLackWalters1993], the projection of a coequalizer an
  epimorphism, the uniqueness of characteristic maps
  (`Geb.FreeTopos.omega_ext`), induction on subobjects, and unique choice
  (`Geb.FreeTopos.unique_choice`, after [DubucSzyld2015]).
  `RoseRecursion.lean` derives the fold of a rose-tree object with a
  parameter (`Geb.FreeTopos.roseRecP`) from the fold into the
  exponential of the parameters, the rose-tree functor being strong
  [GoncharovMiliusSchroderTsampasUrbat2022], and proves it the unique
  arrow with its equation at a construction
  (`Geb.FreeTopos.roseRecP_unique`). `Chosen.lean`
  states a topos with chosen structure and the data objects
  (`Geb.FreeTopos.ChosenTopos`), and `Converse.lean` makes it a model of
  the theory (`Geb.FreeTopos.ChosenTopos.isModel`). `Relations.lean`
  constructs the topos of Lean's types and functional relations
  (`Geb.FreeTopos.relTopos`), which has unique choice by construction.
  `Graphs.lean` shows the graphs of Lean's
  functions closed under the operations with which programs are built,
  so that a development that checks proves equations of Lean functions
  (`Geb.FreeTopos.eq_of_checkDevelopment`), and `Represent.lean` relates
  the model's arrows to Lean functions through representations of values
  (`Geb.FreeTopos.Represents`), `RepresentEq.lean` the equality of two
  arrows, the characteristic map of a diagonal, to the equality of the
  functions they represent (`Geb.FreeTopos.represents_eq`), and an arrow
  into the subobject classifier to its truth
  (`Geb.FreeTopos.represents_truth`), which is the proposition any
  representation of the arrow gives
  (`Geb.FreeTopos.truth_iff_of_represents`); `RepresentNat.lean` represents
  the natural numbers by themselves, with zero, the successor and
  recursion (`Geb.FreeTopos.represents_natRec`); `ArrowValue.lean` gives
  a term with a domain and a codomain a functional relation as its value
  (`Geb.FreeTopos.exists_arrVal_of_dom_cod`).
  `Elementary.lean` constructs a topos with
  chosen structure from an elementary topos with chosen data objects
  (`Geb.FreeTopos.Elementary.chosenTopos`), in a module admitted to
  `Classical.choice` as a correspondence with mathlib's category theory.
  `Unfolding.lean` unfolds definitions in a term, `Infer.lean` infers the
  typing of terms (`Geb.FreeTopos.infers_sound`), and `Check.lean` checks
  shared developments with the inferred typings as an oracle
  (`Geb.FreeTopos.checkTopos_sound`). `Prover/` is a prover of the
  combinators prototyped in Lean: it types terms, rewrites innermost
  first by the axioms and a development's equations, and proves
  equations by normalization and by induction as the uniqueness of
  folds, and its certificates are checked.
  `bootstrap/free-topos/combinator.geb`, in the metalogic's program, is
  the prover written again in the datatype language:
  `GebTests/Prototypes/FreeTopos/Agreement/Combinator.lean` proves each
  of its definitions equal to the
  Lean definition it transcribes at every encoded input and related
  state. `UniqueChoice.lean` states
  unique choice [ContenteMaietti2024] as a proposition, a hypothesis of
  the theorems that need it, and `UniqueChoiceClassical.lean` proves it
  from `Classical.choice`. Tested in `GebTests/Prototypes/FreeTopos.lean`
  and in `GebTests/Prototypes/FreeTopos/`: the prover's library, the
  theorems of Gödel's T proved in the combinators
  (`Benchmark.lean`), and a theorem about Lean's functions from a
  development (`Graphs.lean`). Depends on the modules of
  `Geb/Prototypes/PartialHorn/`, `Geb.Prototypes.RoseTree.Basic`,
  `Geb.Mathlib.CategoryTheory.ElementaryTopos` and
  `Mathlib.CategoryTheory.Endofunctor.Algebra`.
- `Geb/Prototypes/FreeTopos/Internal/` — the Mitchell–Bénabou language
  of the free topos (Section VI.5 of [MacLaneMoerdijk1992]).
  `Syntax.lean` carries its terms, rose trees with de Bruijn variables,
  and `SyntaxLaws.lean` the monad laws of their renaming and substitution
  [AltenkirchChapmanUustalu2015]; `ObjectSubst.lean` substitutes objects
  for a term's object variables by a function of their index, a
  substitution that composes without a bound on the variables.
  `Compile.lean` types a term and
  compiles it to an arrow of the combinators in one pass, the
  interpretation of Part I of [LambekScott1986] as the categorical
  abstract machine [CousineauCurienMauny1987] compiles it, a fold of the
  natural numbers, of a list or of a rose tree, whose start is in the
  fold's context and whose step in its extension, to the fold with a
  parameter [EscardoSimpson2025] (`Geb.FreeTopos.natRecP`,
  `Geb.FreeTopos.listRecP`, `Geb.FreeTopos.roseRecP`) at the variables
  its start or step mentions, and to the combinators' fold when they
  mention none, and compiles the
  language's definitions and object definitions to definitions of the
  combinators. `Params.lean` describes the parameters and the
  environments a fold's start and step compile in. `Sorting.lean`,
  `Semantics.lean`, `Inversion.lean` and `Substitution.lean` prove the
  compiled arrows well sorted, of their types and natural, and
  substitution composition
  (`Geb.FreeTopos.Internal.compile_subst`); `Typing.lean` infers a term's
  type without its arrow, a fold's start in the fold's context and its
  step in that context extended by the variables it binds, the type its
  compilation computes (`Geb.FreeTopos.Internal.typeOf_eq_compile`), by
  which the checker infers types, compiled as a fold of the children's
  types alone that does not rebuild the term at each node
  (`Geb.FreeTopos.Internal.typeOf_eq_typeOfFast`); `Compile.lean`
  compiles the reading of a type's parts from its former's label
  (`Geb.FreeTopos.Internal.prodParts_eq_prodPartsFast` and its
  analogues) and the test of a type by a fold that does not rebuild its
  subtrees (`Geb.FreeTopos.Internal.isTy_eq_isTyFast`); `Square.lean`
  proves that
  compiling agrees with unfolding the language's definitions in every
  model (`Geb.FreeTopos.Internal.compile_unfold`). `Derivation.lean` is
  the checker of derivations, `Geb.FreeTopos.Internal.check`: rewriting
  by the language's equations, and proof by rewriting, cut, propositional
  and function extensionality, the instances of earlier theorems,
  induction on the natural numbers, lists, rose trees and quotients, case
  analysis on coproducts, and the citation of certificates of the
  combinators, the basic axioms and rules of a local set theory
  [RuizHernandezSolorzano2021] with induction. The compiler replaces the
  checker by `Geb.FreeTopos.Internal.checkFast`, proved equal to it
  (`Geb.FreeTopos.Internal.check_eq_checkFast`), whose rewriting weakens
  a hypothesis past the binders it has entered where it reads it rather
  than at each congruence, a delayed renaming in the manner of explicit
  substitutions [AbadiCardelliCurienLevy1991]. Its developments
  (`Geb.FreeTopos.Internal.checkDev`) mix theorems of the language with
  certificates of the combinators and declare definitions, primitive
  arrows, object definitions and quotients. `Soundness.lean` and
  `Proofs.lean` prove the checker sound
  (`Geb.FreeTopos.Internal.check_sound`), and `Development.lean` every
  entry of a development that checks valid, with its definitions
  unfolded in every model of the theory itself
  (`Geb.FreeTopos.Internal.valid_unfoldAll_of_checkDev`), and
  `Composition.lean` the theorems of a development that checks after the
  statements of others, in a model where those are valid
  (`Geb.FreeTopos.Internal.valid_of_checkAfter`), and `Unfolded.lean` a
  formula valid without hypotheses in every model of the constants'
  extension true, with its definitions unfolded, in every model of the
  theory itself (`Geb.FreeTopos.Internal.valid_unfoldAll_holds_of_valid`),
  where a term's arrow has its context's product as domain and its type
  as codomain (`Geb.FreeTopos.Internal.hom_unfoldAll_of_compile`).
  `Logic.lean`
  defines the connectives from equality with their introduction and
  elimination rules, `Connectives.lean` proves their Kripke–Joyal
  conditions (Section VI.6 of [MacLaneMoerdijk1992]) and description by
  unique choice (`Geb.FreeTopos.Internal.description`), and
  `Completeness.lean` proves the language complete by the citation of
  certificates (`Geb.FreeTopos.Internal.exists_certSeq_of_valid`), with
  the round trips of the compilation. `Represent.lean` represents Lean's
  functions by the language's terms in the topos of functional
  relations, `RepresentEq.lean` the equality of two functions by an
  equation (`Geb.FreeTopos.Internal.repC_eq`), and `RepresentLogic.lean`
  Lean's truth, falsity, conjunction, implication and universal and
  existential quantification by the connectives defined from equations
  (`Geb.FreeTopos.Internal.Connectives`), so that a formula without
  variables true there represents a true proposition
  (`Geb.FreeTopos.Internal.holds_of_represents`); `RepresentNat.lean`
  represents the natural numbers' terms, zero, a successor and a fold
  (`Geb.FreeTopos.Internal.repC_natRec`); `RepresentLift.lean`
  carries a representation over constants, in a sorted environment, to
  constants that extend them (`Geb.FreeTopos.Internal.repC_lift`), and a
  definition's arrow to what its body represents over all the constants
  (`Geb.FreeTopos.Internal.rep_def_full`). `Prove.lean` holds the
  reductions of the language's prover prototyped in Lean:
  normalization innermost first or to weak normal forms, earlier theorems
  as rewriting rules found by matching, each with the rewriting
  derivation it computes, which `Geb.FreeTopos.Internal.check` accepts.
  The compiler replaces its reduction by
  `Geb.FreeTopos.Internal.evalFast`, proved equal to it
  (`Geb.FreeTopos.Internal.eval_eq_evalFast`), which weakens a hypothesis
  where a rule reads it, tries at a node only the rules whose left side's
  root may have the node's label, and compares a term with an equation
  among the hypotheses by a fold of the equation's left side computed
  once. `ProveChecked.lean` proves that the
  rewriting derivation each of its reductions computes is one the checker
  accepts with the reduction's result
  (`Geb.FreeTopos.Internal.normalize_checked`,
  `Geb.FreeTopos.Internal.eval_checked`). `Conversion.lean` is the
  checker with a step of conversion beside it,
  `Geb.FreeTopos.Internal.convCheck`: a step of conversion names a
  reduction and its rules and computes the reduction's result alone, the
  base checker's rewriting by the reduction's derivation; an application
  of a theorem finds its instance by matching the theorem's conclusion
  against the formula; every other node is the base checker's step, so
  that it is sound relative to the base checker
  (`Geb.FreeTopos.Internal.convCheck_sound`). The compiler replaces it by
  `Geb.FreeTopos.Internal.convCheckFast`, proved equal to it
  (`Geb.FreeTopos.Internal.convCheck_eq_convCheckFast`), whose steps of
  the base checker are those of `Geb.FreeTopos.Internal.checkFast`. A
  step of conversion computes its result by the reductions of
  `Reduce.lean` (`Geb.FreeTopos.Internal.normalizeR`,
  `Geb.FreeTopos.Internal.evalR`), the projections of the prover's,
  which the compiler replaces by the rules prepared once and by the
  reduction it runs in place of the prover's
  (`Geb.FreeTopos.Internal.normalizeR_eq_normalizeRFast`,
  `Geb.FreeTopos.Internal.evalR_eq_evalRFast`), so that a step takes the
  time of the prover's reduction. `Provers.lean` holds the provers, by
  normalization, induction and case analysis: a proof is a certificate
  of the conversion checker in which a reduction whose derivation has
  more nodes than a bound (`Geb.FreeTopos.Internal.stepBound`) is the
  step that names it by its rules, its fuel and its depth
  (`Geb.FreeTopos.Internal.normalizeC`,
  `Geb.FreeTopos.Internal.evalC`), in place of that derivation, and a
  reduction of a derivation within the bound keeps it, which the checker
  walks sooner than it performs the reduction; the bound is above the
  derivations of the stored developments, whose certificates so hold
  derivations. Its
  step of evaluation
  rewrites a term built of the translation library's arithmetic over
  numerals, its quotient and remainder and its logarithm among it, to
  its value's literal, a numeral, a comparison's result or a pair of
  numerals, computed by the arithmetic of the natural numbers
  (`Geb/Prototypes/FreeTopos/Literals.lean`), where the development's
  theorems include the definitions' equations at the numerals' bits
  (`Geb.FreeTopos.Literals.lemmas`); rewriting by those equations
  reaches that literal, by recursion on the bits
  (`Geb.FreeTopos.Literals.checked_of_eval`). Its step of the machine
  reduces a term by the environment machine of `Machine.lean`
  (`Geb.FreeTopos.Internal.machineReduce`), which evaluates in
  environments of values, lazily, each delayed value computed once, and
  normalizes under abstractions and the steps of folds by evaluating
  them with fresh variables, de Bruijn levels; the
  term rewrites to the result by the base checker's rules
  (`Geb.FreeTopos.Internal.machineReduce_reaches`, `MachineSound.lean`),
  and `GebTests/Prototypes/FreeTopos/Machine.lean` tests it at the
  library's arithmetic. `Holes.lean` checks proof sketches over the
  conversion rules (`Geb.FreeTopos.Internal.ProofHoles.check`). A sketch
  is their free monad with named holes, each declared by a full sequent;
  an occurrence must match its object parameters, context, hypotheses
  and conclusion. Checking reports the remaining sequents, and
  `Geb.FreeTopos.Internal.ProofHoles.valid_of_checks` proves validity
  conditional on them. Checked filling grafts proofs into holes by the
  free monad's substitution and permits further holes. Finishing returns
  a conversion certificate only when no holes remain, proved accepted
  by the conversion checker
  (`Geb.FreeTopos.Internal.ProofHoles.convChecks_of_finish`).
  `Holes/Conditional.lean` defines the universally closed formula of an
  obligation and a direct translation that preserves the goal's term
  context. `Holes/Closed.lean` translates through closed lemmas combined
  by cuts (`Geb.FreeTopos.Internal.ProofHoles.Closed.certify`): the hole
  conditions imply the universally closed original sequent. The result
  has no hypotheses or free term variables and replays in the original
  environment. Its conditional validity assumes no hole valid
  (`Geb.FreeTopos.Internal.ProofHoles.Closed.valid_of_certify`).
  `Holes/Rose.lean` supplies the list-induction lemmas used to derive
  rose-tree uniqueness under closed conditions. `Holes/Sequent.lean`
  transports embedded certificates along the truth-subobject inclusion
  for added hypotheses, retaining intermediate equations as local cuts;
  the typing prover's local-proof mode gives them stable insertion
  indices, reindexed when cuts are assembled. Translation is partial:
  construction or replay can fail, and no totality theorem is claimed.
  The Geb transcription remains.
  `InternalHoles.lean` tests scopes, repeated identities, filling in
  stages, rejected fillings, and completed certificates;
  `InternalHolesConditional.lean`, `InternalHolesClosed.lean` and
  `InternalHolesSequent.lean` test conditional certificates under binders
  and induction, conversion steps citing hypotheses, open rose-tree
  uniqueness, sequent transport and rejection of invalid inputs.
  `ConvDevelopment.lean` checks developments whose
  theorems carry derivations of the base checker or certificates of the
  conversion checker (`Geb.FreeTopos.Internal.checkConvDev`), sound by
  the base development's invariant
  (`Geb.FreeTopos.Internal.valid_of_checkConvDev`), and `ByMachine.lean`
  translates a development's derivations, each join that the machine also
  joins replaced by two steps of the machine, a step at a side whose
  rewriting cites theorems and hypotheses rewriting by those it cites
  (`Geb.FreeTopos.Internal.devByMachine`); the translation is checked
  rather than trusted, and `GebBench/Prototypes/FreeTopos/ByMachine.lean`
  times the stored developments against their translations.
  `Encoding.lean` states the representation of the language's terms,
  rules, constants and entries as trees of numbers, at which the
  agreements of the programs written in Geb are stated, with the reading
  of a tree as the datum it represents, which has a value only at a
  representation (`Geb.FreeTopos.Internal.Encode.encTerm_of_decTerm`),
  and `Accelerate.lean` the reduction by the machine in Lean in place of
  a reduction of trees: the machine at the trees that represent the
  checker's data and the given reduction elsewhere
  (`Geb.FreeTopos.Internal.Accelerate.machineRun`), equal to the given
  reduction where that agrees with the machine at the representations
  (`Geb.FreeTopos.Internal.Accelerate.machineRun_eq`), and the function
  that runs both and compares them
  (`Geb.FreeTopos.Internal.Accelerate.machineRunShadow`).
  `GebBench/Prototypes/FreeTopos/Profile.lean` divides the base checker's
  time on a stored development among its derivations' rules.
  `GebTests/Prototypes/FreeTopos/Literals.lean` proves the equations by
  the prover and tests the evaluation, and
  `GebBench/Prototypes/FreeTopos/Literals.lean` times it against the base
  checker and a step of normalization. Tested in the modules of
  `GebTests/Prototypes/FreeTopos/` named `Internal*.lean`, among them the
  theorems of Gödel's T derived in the language
  (`InternalDerivation.lean`) and proved by the conversion checker
  (`InternalConversion.lean`), its logic, coproducts, rose trees,
  quotients, declared constants, and citations between the two checkers.
  `bootstrap/free-topos/` is the checker written again in the datatype
  language: the partial Horn logic's checker of certificates and
  extension by definitions (`partial-horn.geb`), the theory
  (`theory.geb`), the inference of typings (`infer.geb`), the language's
  terms and compilation (`language.geb`), and the checker of derivations
  and developments (`derivation.geb`).
  `GebTests/Prototypes/FreeTopos/Agreement.lean` proves the checker
  written in Geb equal to `Geb.FreeTopos.Internal.checkDev`, and the
  functions it is built from equal to the Lean definitions they
  transcribe, by
  the method of the checker of Gödel's T: the Lean the bootstrap compiler
  emits from the program, `bootstrap/lean/GebMirror/Metalogic/`, a module
  per layer of the program, is the denotation of each of the program's
  definitions as `Geb.Kernel.load` loads them, checked by the kernel in
  the loading mode `proof` a layer to a generated module
  (`bootstrap/lean/GebMirror/Metalogic/Load/`) and composed in
  `Agreement/Load.lean`, and agrees definition by definition with the
  Lean definitions it transcribes (`Agreement/`): each fold of the program
  is related to a paramorphism of the tree it encodes (`Fold.lean`), and
  the partial Horn logic, the theory, the inference, the language and the
  checker of derivations and developments each agree at every encoded
  input. At every development, its constants, entries and declarations
  encoded, the loaded check gives the encoding of the Lean checker's
  state, without `Classical.choice`; the tests' encodings are the
  proof's (`Agreement/Encode.lean`, those of terms, rules, constants and
  entries the library's of `Internal/Encoding.lean`). The program's
  lists, optional values
  and the combinator prover's computations are instances of templates,
  whose copies of a definition the mirror emits each as a Lean function
  of its own: `Agreement/Templates.lean` states each such definition
  once, and the command of `Agreement/TemplateEquations.lean` equates
  every copy with it. `bootstrap/free-topos/prove.geb`,
  in the same program, is the prover written again in the datatype
  language: `Agreement/Prove.lean` proves its reductions, each with the
  derivation it computes, equal to the Lean prover's at every encoded
  input, at rules related to the normalizer's, and
  `Agreement/Provers.lean` its provers, whose reductions name their
  steps of conversion, equal to Lean's at provers related to Lean's, so
  that the two construct the same certificates. The reader's resolution,
  `bootstrap/reader.geb`, and the printer of kernel terms,
  `bootstrap/printer.geb`, are in the same program, the printer in a
  layer of its own: `Agreement/Printer.lean` proves the printer and its test of
  well-formed terms equal to `Geb.Kernel.printTerm` and `Geb.Kernel.TermWf`,
  `Agreement/Reader.lean` the resolution equal to `Geb.Kernel.resolve` at
  every S-expression and the partial printer to `Geb.Kernel.printTerm?` at
  every term, and the two carry `Geb.Kernel.resolve_of_printTerm?` across,
  so that the reader written in Geb inverts the printer written in Geb.
  The check of elementary-affine certificates, `bootstrap/affine.geb`, is
  a layer of its own: `Agreement/Affine.lean` proves it equal to
  `Geb.Affine.check` at every program and certificate. The checker with a
  step of conversion is the layer after the prover's and before the
  tactics', whose proofs are its certificates: the evaluation at
  literals (`bootstrap/free-topos/literals.geb`), which represents a
  bitstring by the number it denotes and computes the library's
  arithmetic by the kernel's primitives on labels, the environment machine
  (`bootstrap/free-topos/machine.geb`), which applies each level of its
  recursion to lists of jobs and computes each delayed value where it
  builds its node, and the checker (`bootstrap/free-topos/conversion.geb`)
  with its check of a development's declarations. `Agreement/Literals.lean`
  proves the evaluation, its equations and its test of readiness equal to
  `Geb.FreeTopos.Literals.eval`, `Geb.FreeTopos.Literals.lemmas` and
  `Geb.FreeTopos.Literals.ready`; `Agreement/Machine.lean` the machine's
  reduction equal to `Geb.FreeTopos.Internal.machineReduce` at every
  depth of recursion (`machineReduce_eq`), a level being the image of a
  function of its jobs and that function's rounds the step of the
  machine's operations; and `Agreement/Conversion.lean` the checker equal
  to `Geb.FreeTopos.Internal.convCheck` at every encoded certificate none
  of whose steps names a prepared theorem, and its check of a development
  equal to `Geb.FreeTopos.Internal.checkConvDev` (`conversion_agree`).
  The checker's reduction by the machine at the data of a step, every
  argument a tree, is bound in the emitted Lean to the machine in Lean
  (`bootstrap/accelerations`, `scripts/accelerate.py`), and
  `Agreement/Conversion.lean` proves the function bound, and the
  function that runs both, equal to the reduction written in Geb at
  every argument (`machineRun_accel`, `machineRun_shadow`).
  `GebTests/Prototypes/FreeTopos/ConversionMirror.lean` tests the
  evaluation, the machine within each depth of recursion, the checker's
  steps of the machine, the function bound to the reduction and the
  check of a development against Lean's at the library's arithmetic, and
  `GebBench/Prototypes/FreeTopos/MachineMirror.lean` measures the
  checkers' times and that of the reduction written in Geb with no
  function bound.
  Depends on the modules of `Geb/Prototypes/FreeTopos/` above and
  `Geb.Prototypes.PartialHorn.Completeness`.
- `Geb/Prototypes/FreeTopos/Translation.lean` — the translation of the
  kernel's types and terms into the internal language
  (`Geb.FreeTopos.Translation.term`): a label is a bitstring in the
  bijective numeration of [Oitavem2010], the type of trees the rose-tree
  object over the bitstrings, and the kernel's primitives, folds and
  iteration applications of the definitions of a library
  (`Geb.FreeTopos.Translation.lib`), the fold whose step sees the node the
  rose-tree fold at pairs of a rebuilt node and its value
  (`Geb.FreeTopos.Translation.paraT`). `TranslationLibrary.lean` proves that
  each definition of the library represents the function it computes,
  and `TranslationKernel.lean` the fundamental lemma: the translation of a
  well-typed kernel term represents its denotation
  (`Geb.FreeTopos.Translation.repC_term`). `TranslationSound.lean` proves
  that a program's translation represents the globals the kernel loads
  (`Geb.FreeTopos.Translation.rep_program`) and that an equation between
  kernel terms whose translation the internal language's checker proves
  holds of their denotations
  (`Geb.FreeTopos.Translation.translation_sound`), at every type of first
  order (`Geb.FreeTopos.Translation.thm_valid`), and at every type under
  unique choice (`Geb.FreeTopos.Translation.thm_valid_of_uniqueChoice`),
  which `TranslationSoundClassical.lean` discharges by
  `Classical.choice`. `TranslationExtension.lean` reads terms over
  constants that extend a translation's, built from references to the
  translated globals by application, pairing, projections and the
  library's children, as functions of the loaded globals' values
  (`Geb.FreeTopos.Translation.RepK`), a test as the proposition that a
  kernel tree's label is not zero
  (`Geb.FreeTopos.Translation.repC_test`), and an equation at a type of
  first order as an equality of kernel values
  (`Geb.FreeTopos.Translation.repC_eqK`); a represented context carries
  its value, its environment's representation and its sortedness under
  binders (`Geb.FreeTopos.Translation.RepCtx`), in which the
  translation's constants, the library's conditional, its test of
  equality of labels, and its label, leaf and tail of a tree's children
  are read. Tested in `GebTests/Prototypes/FreeTopos/`:
  `Translation.lean` computes with the library, `TranslationProofs.lean`
  proves theorems of Gödel's T about the translated
  programs, which `TranslationSources.lean` compiles from their sources,
  `Agreement/Translation.lean` proves the translation written
  again in the datatype language, `bootstrap/free-topos/translation.geb`,
  equal to it at every program, translated program's constants and
  theorem of Gödel's T, by the method of the checker's agreement, and
  `Weakening.lean` and `Substitution.lean` prove that the kernel's type
  checker written in Geb, `bootstrap/check.geb`, preserves
  types by the weakening and substitution of `bootstrap/subst.geb`, each
  of these developments, as those after them, reading the definitions of
  the program it is about from the program's image, a module of
  `bootstrap/lean/GebMirror/Image/` that `scripts/bootstrap.sh` writes
  from the program's manifest (`Geb.Kernel.definitionsOfHex`), so that it
  depends on the program and not on a compiler's source;
  `NormalizationBase.lean`, `NormalizationConst.lean`,
  `NormalizationRel.lean` and `Normalization.lean` prove, as one theorem
  of the internal language over all terms, the fundamental lemma of a
  logical relation [Tait1967] between the values of the evaluator written
  in Geb, `bootstrap/eval.geb`, and the types `bootstrap/check.geb`
  gives: a well-typed term's evaluation converges, from some level of
  fuel on, to a value related at its type, each module proving its
  theorems after those of the one before it; `DatatypeBase.lean` states
  the soundness of the datatype language's stage-1 compiler, the typing
  of `bootstrap/stage1/typing.geb` and the expansion and erasure of
  `bootstrap/stage1/datatype.geb` composed with the reader and the
  evaluator, in the program of `bootstrap/datatype-soundness.manifest`,
  whose last sources, `bootstrap/proofs/weakening.geb` and
  `bootstrap/proofs/datatype-soundness.geb`, hold the definitions the
  statements add, by a relation extending that one at the datatypes, and
  proves it at atoms, `DatatypeList.lean` at the keywords' forms, one
  keyword at a time, given it at their elements, `DatatypeCaseSound.lean`
  at the case analyses, `DatatypeCataSrc.lean` at the structural
  recursions, and `DatatypeClosed.lean` at every tree, given what the
  compilers ensure of a whole program; `DatatypeRecognizer.lean` proves
  that a generated recognizer decides membership and
  `DatatypeConstructor.lean` that a generated constructor is related at
  its type; `DatatypeProgram.lean` states the soundness at a whole
  program and proves the typing's runs over a program's forms,
  `DatatypeProgramRuns.lean` proves the runs of the expansion, the
  reader and the kernel's check over them, the invariants the reading
  of a definition preserves, the run that tests the definitions'
  bodies and the expansion's and the typing's steps at a datatype's
  declaration, and `DatatypeProgramStep.lean` proves the soundness of a
  program by induction on its forms at all states of those passes, each
  form's kind read off the expansion's step at it and the recognizers'
  agreement with membership kept with the states' invariant, a
  recognizer's atom occurring among the atoms of the forms that end with
  `.member` where it occurs in the forms, given that
  each definition's body the expansion writes is a source form at the
  numeral abbreviations before it, which that run tests, that the tree
  datatypes' keyword heads no form, that no name a form declares is one
  of the implementation's, that each marker is the one its datatype's
  atom finds, names its datatype by an atom other than the types the
  typing reads first and has constructors of distinct labels, and that
  the digits of a label read as the label and are fixed by the expansion
  of numeral abbreviations; `DatatypeProgramCtor.lean` proves a
  constructor's definition sound at those states,
  `DatatypeProgramData.lean` the induction's step at a datatype's
  declaration, through the datatype's node, its constructors'
  definitions and its marker, and `DatatypeProgramSound.lean` lists the
  developments in the order in which each continues from those before
  it;
  `TreeCases.lean` exercises the case analysis of a tree variable in any
  context and rewriting under a test, and `Expansion.lean` proves with
  them that the expansion of the datatype language,
  `bootstrap/datatype.geb`, is the
  identity on programs of kernel forms. Those modules search for the
  developments, whose certificates `StoredWriter.lean` writes,
  `bootstrap/certificates/`, the table of each development's distinct
  nodes (`Stored.lean`), each theorem with its certificate of the
  conversion checker, which holds a derivation of each reduction, none
  reaching the provers' bound, so that it is a derivation of the base
  checker; the modules of
  `Certified/` read the
  certificates of weakening, substitution, the expansion's identity, the
  lemmas of trees, the fundamental lemma and the datatype language's
  soundness, and state that
  each development proves its theorem in the program it is about, a fact
  Lean's evaluator decides (`docs/rules/ci-and-workflow.md`
  § Certificates), a development that continues from others being checked
  after their statements and composed by validity, and the certificates
  one search writes being checked one after another by one evaluation
  (`Certified/Chain.lean`). The developments of the datatype language's
  soundness are read in one module (`Certified/DatatypeDeclarations.lean`),
  which each module checking them imports with no other check, so that
  Lake builds the checks at the same time, and one module composes them
  by validity (`Certified/DatatypeValid.lean`). The constants of the
  datatype language's
  soundness are ones the check accepts, each definition compiling over
  those before it (`Certified/DatatypeAccepted.lean`), so that the
  program has models, and the soundness of a whole program, as one
  formula with its definitions unfolded, is true in every model of the
  theory of a topos (`Certified/DatatypeProgramTheory.lean`); read in the
  topos of types and functional relations, its hypotheses and its
  conclusion are predicates of the lists of forms, each the truth of its
  formula's arrow, and the conclusion holds of every list of which the
  hypotheses hold (`Certified/DatatypeProgramReading.lean`). The
  soundness's constants extend those of the compilers' translated
  program, whose definitions represent the globals the kernel loads
  (`Certified/DatatypeTranslated.lean`); the hypotheses that the
  compiler's passes succeed represent statements about those globals'
  values, at the kernel types the evaluator checks for them, that a tree
  they compute has a label other than zero or that two are equal
  (`Certified/DatatypePasses.lean`), and the soundness
  holds where the loaded compilers' passes succeed on a kernel list of
  forms and the remaining hypotheses hold of the list that represents it
  (`Certified/DatatypeProgramPasses.lean`). The definitions the
  conclusion is stated by, which the evaluator finds at their indices
  (`Certified/DatatypeAccepted.lean`), represent functions and
  predicates of Lean built from the loaded globals' values: addition,
  convergence of a function of the fuel, the quantification over a list
  and the evaluator's functions at a level
  (`Certified/DatatypeStatements.lean`), the relation at a type of the
  datatype language, a fold of the type's tree
  (`Certified/DatatypeRelation.lean`), and the conclusion's formulas,
  that each definition the typing gives a type evaluates to a value
  related at the type and that each datatype's recognizer decides
  membership (`Certified/DatatypeConclusion.lean`); the soundness
  concludes that statement of Lean where the loaded compilers' passes
  succeed and the remaining hypotheses hold
  (`Certified/DatatypeProgramConclusion.lean`). The prelude's right fold
  and a pass's run over a list represent Lean's folds
  (`Certified/DatatypeFolds.lean`), so the remaining hypotheses
  represent statements about the loaded globals' values too: the run of
  the test that the definitions' bodies are source forms, what the
  soundness assumes of the markers, their names and constructors and of
  the numerals, and what it assumes of each form
  (`Certified/DatatypeHypotheses.lean`). Every kernel list of trees
  being represented, the soundness is a statement of the kernel's lists
  of forms alone, with each hypothesis explicit
  (`Certified/DatatypeProgramExplicit.lean`). The kernel loads the
  program the soundness is stated in, `bootstrap/datatype-soundness.manifest`,
  to the Lean the bootstrap compiler emits from it,
  `bootstrap/lean/GebMirror/DatatypeSoundness.lean`, each step of the
  loading checked by the kernel (`Certified/DatatypeLoad.lean`), and the
  program loaded has the definitions of the one the soundness reads, as
  Lean's evaluator decides, so the values the soundness reads are the
  mirror's definitions (`Certified/DatatypeMirror.lean`). Of them the
  two facts about the numerals' digits hold: the reader reads the
  typing's digits of a label as the label, and the expansion of numeral
  abbreviations fixes them (`Certified/DatatypeNumerals.lean`). The
  soundness is then a statement about the mirror's functions, with no
  parameter but a program's forms
  (`Certified/DatatypeProgramMirror.lean`). The compiler's passes
  succeed on the forms at which each of its steps from the expansion on
  gives a result, the typing's rejection being the absent name wherever
  it is not labelled as a name (`Certified/DatatypeEntry.lean`), so the
  soundness is one of the forms the compiler accepts
  (`Certified/DatatypeProgramAccepted.lean`). At the type of trees and
  at a datatype the relation of a value to the type is a fact about the
  evaluator alone, the value being a tree's quotation and, at a
  datatype, the tree a member of it (`Certified/DatatypeMembers.lean`),
  so in an accepted program a definition of one of those types evaluates
  to such a quotation (`Certified/DatatypeProgramMembers.lean`). The
  [bootstrap chapter](../manual/GebManual/Bootstrap.lean) records the
  metalogic, the choices that fixed its form, and the proofs about the
  compiler's components made in it. Depends on the modules of
  `Geb/Prototypes/FreeTopos/Internal/`, `Geb.Prototypes.Kernel.Reader`,
  `Geb.Prototypes.GoedelT.Equations` and
  `Geb.Prototypes.Computability.Oitavem.Word`.
- `Geb/Prototypes/FreeTopos/Tactics.lean` — the tactics the proofs about
  the compiler's components compose from the internal language's prover
  (`Geb.FreeTopos.Internal.byNorm` and the provers beside it), each a
  prover of certificates of the conversion checker: proofs by
  reduction to a depth (`Tactics/Reduction.lean`), by induction and case
  analysis of lists, bitstrings, rose trees and coproducts
  (`Tactics/Induction.lean`), with hypotheses cut in as rewriting rules,
  their instances, and implications introduced and eliminated
  (`Tactics/Hypotheses.lean`), by the instances of hypotheses and case
  analysis of the variables the sides are stuck on
  (`Tactics/Search.lean`), by case analysis of a tree variable by
  Lambek's lemma and rewriting under a conditional's mask
  (`Tactics/Trees.lean`), and by cases on the constructor of a member of
  a datatype, under the hypothesis of membership that a recognizer of
  the datatype language states: the hypothesis reverted, the tree, its
  label's bits and its children split, and the hypothesis refuted at
  every tree that is no member, a comparison of the number of children
  stuck on a list's tail decided by the cases of the lowest bits of the
  tail's length (`Tactics/Members.lean`). Tested by the proofs of
  `GebTests/Prototypes/FreeTopos/` that use them: `TranslationProofs.lean`,
  `Weakening.lean`, `Substitution.lean`, `TreeCases.lean`,
  `Expansion.lean` and, for the members of datatypes, `Members.lean`,
  whose program is recognizers written as the expansion writes them.
  `bootstrap/free-topos/tactics.geb`, in the
  metalogic's program, is the tactics written again in the datatype
  language: `Agreement/Tactics.lean` proves each of its definitions
  equal to the Lean definition it transcribes at every
  encoded input, at rules related to the normalizer's and provers related
  to Lean's. Depends on `Geb/Prototypes/FreeTopos/Translation.lean` and
  the modules of `Geb/Prototypes/FreeTopos/Internal/`.
- `Geb/Prototypes/RelSeparation.lean` — whether separating a
  proof-relevant relation, a span, to its image commutes with the type
  formers, over the point and over the walking arrow. The dependent sum
  commutes, constructively and with no hypothesis
  (`GebProto.RelSeparation.sep_sigmaRel_iff`); the dependent product
  commutes exactly when an inhabited family has an inhabited product
  (`GebProto.RelSeparation.piSepCommutes_iff_choiceForFamilies`), and over
  the walking arrow it fails with no choice principle in question
  (`GebProto.RelSeparation.not_arrowPiSepCommutes`). No declaration
  depends on `Classical.choice`. Tested in
  `GebTests/Prototypes/RelSeparation.lean`. Depends on Lean core alone.
