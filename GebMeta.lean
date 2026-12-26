/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public meta import Batteries.Linter.Basic
public meta import Lean.Util.CollectAxioms
public meta import Lean.Elab.DocString
public meta import Lean.DocString.Syntax
public meta import Lean.Elab.DocString.Builtin.Parsing

/-!
# Axiom-hygiene linter and the `{citeKey}` docstring role

`detectNonstandardAxiom` is an `@[env_linter]` that fails
`lake lint` when a declaration depends on any axiom outside the
permitted set for its module. For most modules the permitted set
is `{propext, Quot.sound}`; modules in `classicalAllowedModules`
additionally permit `Classical.choice`. Axiom collection does not
descend into the constants of `upstreamChoiceRoots`, upstream
constants whose `Classical.choice` dependency is confined to proof
terms or selects the unique element of a type proved subsingleton. The
axioms of the modules in
`loadingAxiomModules`, the loading of the programs whose agreement with
Lean is proved, stated without proof in the loading mode `native`, are
permitted to every declaration in that mode and to none in the mode
`proof`, as the environment variable `GEB_LOADING` selects. The axioms of
the modules in `evaluationAxiomModules`, facts that Lean's evaluator
established and the command `evaluation_axiom` declared, the checks of
the developments certificates store, are permitted to every declaration
in either mode.

`citeKey` is a docstring role for literate modules
(`docs/rules/lean-coding.md` § Literate modules): ``{citeKey}`Key` ``
resolves `Key` in the repository's `docs/references.bib` at
elaboration, failing on an unknown key, and renders as the key with
the formatted entry disclosed on demand. `loadBibliography` is the
parsed bibliography it and the manual's generated entries share.

## Main definitions

* `GebMeta.detectNonstandardAxiom` — the linter.
* `GebMeta.classicalAllowedModules` — the exact module names
  additionally permitted to depend on `Classical.choice`.
* `GebMeta.upstreamChoiceRoots` — the upstream constants at which
  axiom collection stops.
* `GebMeta.loadingAxiomModules` — the exact module names whose axioms
  the loading mode `native` permits.
* `GebMeta.evaluationAxiomModules` — the exact module names whose
  axioms every mode permits.
* `citeKey` — the docstring role, at the root namespace.
* `GebMeta.loadBibliography` — the parsed `docs/references.bib` of
  the repository containing a given source file.

## Implementation notes

The linter collects axioms as `Lean.collectAxioms` (core Lean, in
`Lean/Util/CollectAxioms.lean`), the primitive `#print axioms` uses,
does, except that it stops at `upstreamChoiceRoots`. `Lean.collectAxioms`
reads, for an imported constant, the axiom set its module recorded at
export, which cannot exclude a root, so `collectAxiomsStopping` walks the
constants' bodies itself, caching each constant's result for the process.
The linter is built on the `Linter` interface and `@[env_linter]`
attribute of `Batteries/Linter/Basic.lean`. The module lives
outside the `Geb` and `GebTests` namespaces so the linter
does not audit its own metaprogramming code.

The bibliography parser reads the subset of BibTeX the repository's
file is written in: brace-delimited fields, nested braces, `\url`,
and TeX accent commands, which become the letter followed by its
combining mark. BibtexQuery, the parser doc-gen4 uses for its own
References page, is not in `module` form and so cannot be imported
here. The role's output is a core docstring footnote, which Verso's
renderers show as a disclosure whose summary is the key in brackets;
core's Markdown conversion, which doc-gen4 reads, writes it as a
Markdown footnote.

## Tags

axioms, linter, constructive
-/

public meta section

open Lean Meta

namespace GebMeta

/-- Axioms a constructive development permits: `propext` and
`Quot.sound`. -/
def standardAxioms : NameSet :=
  (({} : NameSet).insert ``propext).insert ``Quot.sound

/-- Exact module names additionally permitted to depend on
`Classical.choice` (and only `Classical.choice`): a module with no
choice-free content of its own left to state, either because it is a
wrapper whose content is packaging or because its subject is the
correspondence between a concept developed here and a concept of an
external Lean library (Batteries, mathlib, CSLib) that itself uses
`Classical.choice`; the `GebTests` parallel of such a module (a test of a
`Classical`-allowed module is itself `Classical`-dependent); the
axiom-linter's own test fixture; every `GebManual` module holding a
`#doc` document or a bibliography entry, whose document objects depend
on `Classical.choice` through Verso's own definitions, so that a
literate module under `manual/` is held to the strict set while the
chapters that include it are not; and `GebManual.BibTeX`, elaboration
code whose monads depend on it. Feature branches append the module
names their own such modules occupy. -/
def classicalAllowedModules : NameSet :=
  [`GebTests.Prototypes.AxiomLinterClassicalFixture,
   `Geb.Prototypes.PHOAS.Category,
   `Geb.Prototypes.Computability.SizeBounded.Polynomial,
   `Geb.Prototypes.Computability.SizeBounded.MachineBound,
   `Geb.Prototypes.Computability.Kristiansen.MachineBound,
   `Geb.Prototypes.Computability.MultiTape.OutputString,
   `Geb.Prototypes.Computability.MultiTape.Rename,
   `Geb.Prototypes.Computability.MultiTape.RunFrom,
   `Geb.Prototypes.Computability.MultiTape.Computes,
   `Geb.Prototypes.Computability.MultiTape.OfTr,
   `Geb.Prototypes.Computability.Oitavem.Machine.SpaceTime,
   `Geb.Prototypes.Computability.Oitavem.Machine.Read,
   `Geb.Prototypes.Computability.Oitavem.Machine.While,
   `Geb.Prototypes.Computability.Oitavem.Machine.Repeat,
   `Geb.Prototypes.Computability.Oitavem.Machine.CountOutput,
   `Geb.Prototypes.Computability.Oitavem.Machine.ReadOutput,
   `Geb.Prototypes.Computability.Oitavem.Machine.Generated,
   `Geb.Prototypes.Computability.Oitavem.Machine.Allocate,
   `Geb.Prototypes.Computability.Oitavem.Machine.Reader,
   `Geb.Prototypes.Computability.Oitavem.Machine.Compose,
   `Geb.Prototypes.Computability.Oitavem.Machine.Counter,
   `Geb.Prototypes.Computability.Oitavem.Machine.Segment,
   `Geb.Prototypes.Computability.Oitavem.Machine.Subtraction,
   `Geb.Prototypes.Computability.Oitavem.Machine.MapOutput,
   `Geb.Prototypes.Computability.Oitavem.Machine.Initial,
   `Geb.Prototypes.Computability.Oitavem.Machine.Capture,
   `Geb.Prototypes.Computability.Oitavem.Machine.Recursion,
   `Geb.Prototypes.Computability.Oitavem.Machine.RecursiveLength,
   `Geb.Prototypes.Computability.Oitavem.Machine.Realizer,
   `Geb.Prototypes.Computability.Oitavem.Machine.Realizer.Reader,
   `Geb.Prototypes.Computability.Oitavem.Machine.Realizer.Initial,
   `Geb.Prototypes.Computability.Oitavem.Machine.Realizer.Compile,
   `Geb.Prototypes.Computability.Oitavem.Machine.Realizer.Loop,
   `Geb.Prototypes.Computability.Oitavem.Machine.Realizer.Retained,
   `Geb.Prototypes.Computability.Oitavem.Machine.Realizer.Recursion,
   `GebTests.Prototypes.Computability.Oitavem.Machine,
   `Geb.Prototypes.BitStream.Oitavem.Machine,
   `Geb.Prototypes.BitStream.Oitavem.Tree,
   `GebTests.Prototypes.BitStream.Oitavem,
   `GebManual.AfterBootstrap,
   `GebManual.BibTeX,
   `GebManual.Authoring,
   `GebManual.Geb,
   `GebManual.Bibliography,
   `GebManual.Bootstrap,
   `GebManual.CheckingCost,
   `GebManual.DecisionProblems,
   `GebManual.Introduction,
   `GebManual.PHOAS,
   `GebManual.QuotientPRA,
   `GebManual.Root,
   `GebManual.Tutorial,
   `GebManual.Tutorial.Install,
   `GebManual.Tutorial.FirstProgram,
   `GebManual.Tutorial.Trees,
   `GebManual.Tutorial.Definitions,
   `GebManual.Tutorial.Lists,
   `GebManual.Tutorial.Datatypes,
   `GebManual.Tutorial.Modules,
   `GebManual.Tutorial.Documentation,
   `GebManual.Tutorial.Holes,
   `GebManual.Tutorial.Requests,
   `GebManual.Tutorial.Proofs,
   `GebManual.Tutorial.Editors,
   `GebManual.Tutorial.Keeping,
   `GebManual.Tutorial.Solutions,
   `GebManual.ValueRepresentation,
   `GebManual.WTypes,
   `Geb.Prototypes.PresheafIRProto.Functor,
   `Geb.Prototypes.LargeIR.Grothendieck,
   `GebTests.Prototypes.LargeIR.Grothendieck,
   `Geb.Mathlib.Data.PFunctor.Slice.Functor,
   `Geb.Mathlib.Data.PFunctor.Presheaf.Functor,
   `GebTests.Mathlib.Data.PFunctor.Slice.Functor,
   `GebTests.Mathlib.Data.PFunctor.Presheaf.Functor,
   `Geb.Mathlib.Data.PFunctor.Univariate.Initial,
   `GebTests.Mathlib.Data.PFunctor.Univariate.Initial,
   `Geb.Mathlib.CategoryTheory.DiscreteFibration.Packaged,
   `GebTests.Mathlib.CategoryTheory.DiscreteFibration.Packaged,
   `Geb.Mathlib.CategoryTheory.Grothendieck.Basic,
   `Geb.Mathlib.CategoryTheory.Grothendieck.Functor.Between,
   `Geb.Mathlib.CategoryTheory.Grothendieck.Functor.From,
   `Geb.Mathlib.CategoryTheory.Grothendieck.Functor.To,
   `GebTests.Mathlib.CategoryTheory.Grothendieck.Basic,
   `GebTests.Mathlib.CategoryTheory.Grothendieck.Functor,
   `Geb.Mathlib.CategoryTheory.FinSetSkel.Skeleton,
   `GebTests.Mathlib.CategoryTheory.FinSetSkel.Skeleton,
   `Geb.Mathlib.CategoryTheory.ElementaryTopos,
   `GebTests.Mathlib.CategoryTheory.ElementaryTopos,
   `Geb.Mathlib.CategoryTheory.FinSetSkel.Coequalizer,
   `GebTests.Mathlib.CategoryTheory.FinSetSkel.Coequalizer,
   `Geb.Mathlib.CategoryTheory.FinSetSkel.Shapes.Instances,
   `GebTests.Mathlib.CategoryTheory.FinSetSkel.Shapes.Instances,
   `Geb.Mathlib.CategoryTheory.FinSetSkel.Exponential.Closed,
   `GebTests.Mathlib.CategoryTheory.FinSetSkel.Exponential.Closed,
   `Geb.Mathlib.CategoryTheory.FinSetSkel.Equalizer.Limits,
   `GebTests.Mathlib.CategoryTheory.FinSetSkel.Equalizer.Limits,
   `Geb.Mathlib.CategoryTheory.FinSetSkel.Classifier.Instance,
   `GebTests.Mathlib.CategoryTheory.FinSetSkel.Classifier.Instance,
   `Geb.Mathlib.CategoryTheory.FinSetSkel.ElementaryTopos,
   `GebTests.Mathlib.CategoryTheory.FinSetSkel.ElementaryTopos,
   `Geb.Mathlib.CategoryTheory.FinCat.FinCategory,
   `GebTests.Mathlib.CategoryTheory.FinCat.FinCategory,
   `Geb.Prototypes.Computability.TreeScanner.Steps,
   `Geb.Prototypes.Computability.TreeScanner.Bound,
   `Geb.Prototypes.Computability.BitTree.Steps,
   `Geb.Prototypes.Computability.BitTree.Bound,
   `Geb.Prototypes.Computability.Mazzanti.Bound,
   `Geb.Prototypes.Computability.BitTree.BinaryMachine.Steps,
   `Geb.Prototypes.Computability.BitTree.BinaryMachine.Carry,
   `Geb.Prototypes.Computability.BitTree.BinaryMachine.Return,
   `Geb.Prototypes.Computability.BitTree.BinaryMachine.Macro,
   `Geb.Prototypes.Computability.BitTree.BinaryMachine.Simulation,
   `Geb.Prototypes.Computability.BitTree.BinaryMachine.BitStep,
   `Geb.Prototypes.Computability.BitTree.BinaryMachine.Execution,
   `Geb.Prototypes.Computability.BitTree.BinaryMachine.Bound,
   `Geb.Prototypes.Computability.BitTree.Elias.MachineSteps,
   `Geb.Prototypes.Computability.BitTree.Elias.MachineCounter,
   `Geb.Prototypes.Computability.BitTree.Elias.MachineRead,
   `Geb.Prototypes.Computability.BitTree.Elias.MachineEmpty,
   `Geb.Prototypes.Computability.BitTree.Elias.MachinePayload,
   `Geb.Prototypes.Computability.BitTree.Elias.MachineHeader,
   `Geb.Prototypes.Computability.BitTree.Elias.MachineHeaderBound,
   `Geb.Prototypes.Computability.BitTree.Elias.MachineSimpleBound,
   `Geb.Prototypes.Computability.BitTree.Elias.MachineBit,
   `Geb.Prototypes.Computability.BitTree.Elias.MachineEnd,
   `Geb.Prototypes.Computability.BitTree.Elias.Execution,
   `Geb.Prototypes.Computability.BitTree.Elias.Bound,
   `GebTests.Prototypes.Computability.TreeScanner.Machine,
   `Geb.Prototypes.Computability.BitTreeScanner.Steps.Basic,
   `Geb.Prototypes.Computability.BitTreeScanner.Steps.Seek,
   `Geb.Prototypes.Computability.BitTreeScanner.Steps.Count,
   `Geb.Prototypes.Computability.BitTreeScanner.Steps.Leaf,
   `Geb.Prototypes.Computability.BitTreeScanner.Steps.Bit,
   `Geb.Prototypes.Computability.BitTreeScanner.Steps.Run,
   `Geb.Prototypes.Computability.BitTreeScanner.Bound,
   `GebTests.Prototypes.Computability.BitTreeScanner.Machine,
   `Geb.Prototypes.Computability.BitTree.EliasBinary.Increment,
   `Geb.Prototypes.Computability.BitTree.EliasBinary.Steps,
   `Geb.Prototypes.Computability.BitTree.EliasBinary.Simple,
   `Geb.Prototypes.Computability.BitTree.EliasBinary.PassOne,
   `Geb.Prototypes.Computability.BitTree.EliasBinary.Zeros,
   `Geb.Prototypes.Computability.BitTree.EliasBinary.SizeRead,
   `Geb.Prototypes.Computability.BitTree.EliasBinary.LengthRead,
   `Geb.Prototypes.Computability.BitTree.EliasBinary.Payload,
   `Geb.Prototypes.Computability.BitTree.EliasBinary.BitStep,
   `Geb.Prototypes.Computability.BitTree.EliasBinary.Execution,
   `Geb.Prototypes.Computability.BitTree.EliasBinary.Bound,
   `GebTests.Prototypes.Computability.TreeScanner.Machine,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Program,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Emit,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Seq,
   `Geb.Prototypes.Computability.SizeBounded.Machine.SeqFin,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Phase.Return,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Phase.Clear,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Phase.Walk,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Phase.Sbs,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Phase.Write,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Phase.Input,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Phase.Output,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Wrapper,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Main,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Exec,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Primitives.Copy,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Primitives.Const,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Primitives.Sbs,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Primitives.CopyRev,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Loop.Basic,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Loop.Phases,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Loop.Iter,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Loop.Transforms,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Compile.Correct,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Compile.Comp,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Compile.Body,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Compile.Srn,
   `Geb.Prototypes.Computability.SizeBounded.Machine.Compile.Theorem,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.Contract,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.While,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.Branch,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.Phase.Inc,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.Phase.Dec,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.Phase.InputMove,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.Phase.ReadBit,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.Phase.EmitRight,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.Primitives.Pop,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.Primitives.Seek,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.Primitives.ReadInput,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.Primitives.Count,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.Primitives.EmitSuffix,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.Compile.Basic,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.Compile.Correct,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.Compile.Family,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.Compile.LoopEval,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.Compile.Comp,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.Compile.Body,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.Compile.Srn,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.Compile.Theorem,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.Wrapper,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.Machine.Main,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.EliasTree.Machine,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.WTree.Machine,
   `Geb.Prototypes.Computability.SizeBounded.Logspace.WTree.SigMachine,
   `GebTests.Prototypes.Computability.SizeBounded.Machine,
   `GebTests.Prototypes.Computability.SizeBounded.Logspace.Machine,
   `Geb.Prototypes.Typechecker.Instances,
   `GebTests.Prototypes.Typechecker.Instances,
   `GebTests.Prototypes.ProgramCommand,
   `GebTests.Prototypes.FreeTopos.Agreement.TemplateEquations,
   `GebTests.Prototypes.FreeTopos.StoredWriter,
   `Geb.Prototypes.Kernel.LoadCommand,
   `Geb.Prototypes.Kernel.ManifestCommand,
   `Geb.Prototypes.Kernel.MarkupVerso,
   `GebTests.Prototypes.Kernel.MarkupVerso,
   `Geb.Prototypes.FreeTopos.Topos,
   `Geb.Prototypes.FreeTopos.Elementary,
   `Geb.Prototypes.FreeTopos.UniqueChoiceClassical,
   `Geb.Prototypes.FreeTopos.TranslationSoundClassical].foldl (·.insert ·)
    ({} : NameSet)

/-- Upstream constants at which axiom collection stops: each, in a
library this repository does not change, has choice-free data and a
`Classical.choice` dependency confined to its proof terms, or applies
`Classical.choice` only to select the unique element of a type proved
to have at most one, so that holding a declaration to the strict set
does not exclude the constant.
Lean core's `Fin.instMin` and `Fin.instMax` (`Init.Data.Fin.MinMax`),
whose values are `⟨min a b, _⟩` and `⟨max a b, _⟩`, `Fin.val_min` and
`Fin.val_max`, which are `rfl` and state them, and
`Fin.instLinearOrderPackage` (`Init.Data.Fin.Package`), whose data is
`Nat`'s comparison, prove their bounds and laws by the `Std` order
lemmas of `Init.Data.Order.Lemmas`, which are proved with `classical`
for an arbitrary total order. mathlib's `Fin.instLinearOrder` is built
on the first four, so the order of `Fin n`, with every declaration
over the walking arrow `Fin 2`, would otherwise depend on
`Classical.choice`. Lean core's `String.toList` (`Init.Data.String.Basic`)
decodes a string's UTF-8 bytes by `ByteArray.utf8Decode?`, defined in
the same module; `Classical.choice` enters its closure only
through the proofs of that decoder's bounds, which reach
`Nat.testBit_two_pow_sub_succ` (`Init.Data.Nat.Bitwise.Lemmas`), so the
name of a function given as a string literal would otherwise depend on
`Classical.choice`. Lean core's `instLinearOrderPackageUInt8`,
`instLinearOrderPackageUInt32`, `instLinearOrderPackageUInt64`
(`Init.Data.UInt.Package`),
`String.instLinearOrderPackage` (`Init.Data.String.Compare`) and
`Char.instLinearOrderPackage` (`Init.Data.Char.Package`) are built by
`Std.LinearOrderPackage.ofLE` from the type's own comparison and prove
their laws, as `Fin.instLinearOrderPackage` does, by the `Std` order
lemmas of `Init.Data.Order.Lemmas` and `Init.Data.Ord.Basic`, so the order
of bytes, of words, of characters and of strings would otherwise depend on
`Classical.choice`. mathlib's `instLawfulBCmpCompare_mathlib`
(`Mathlib.Order.Defs.LinearOrder`), the `Prop` instance relating a linear
order's `compare` to its order, is proved by a lemma of
`Init.Data.Ord.Basic` of the same kind. mathlib's `Sigma.eq`
(`Mathlib.Data.Sigma.Basic`) is proved by `grind`, which argues by
contradiction, so an equivalence whose inverse law it proves, such as
`Equiv.piEquivSubtypeSigma`, would otherwise depend on `Classical.choice`.
Lean core's `Std.Legacy.Range.forIn_eq_forIn_range'`
(`Init.Data.Range.Lemmas`), the one public lemma that turns a loop over a
range into a loop over its list, is proved through a private lemma of
`Init.Data.Nat.Lemmas` that decides a proposition classically, so every
proof about a loop over a range would otherwise depend on
`Classical.choice`.
Lean core's `WellFounded.fixF`
(`Init.WF`), through which `WellFounded.fix` and so every definition by
well-founded recursion is defined, is the value of
`Classical.choice (WellFounded.FixGraph.nonempty F a)`: the element of
the subtype of values satisfying the graph `WellFounded.FixGraph F x` of
the fixpoint, which `WellFounded.FixGraph.unique` proves has at most one
element, so the choice selects no data the recursion does not determine;
its companion `WellFounded.fixGraph_fixF`, the proof that this value
satisfies the graph, is the `property` of the same choice.
Lean core's `Nat.land`, defined by well-founded recursion, tests the
case masks of the eliminators Lean generates for a `match` on an
inductive type with many constructors (`Nat.hasNotBit`), so nearly every
definition by pattern matching would otherwise depend on
`Classical.choice`. An entry is removed once the upstream definition or
proof is constructive. -/
def upstreamChoiceRoots : NameSet :=
  NameSet.ofList [``Fin.instMin, ``Fin.instMax, ``Fin.val_min, ``Fin.val_max,
    ``Fin.instLinearOrderPackage, ``String.toList, ``instLinearOrderPackageUInt8,
    ``instLinearOrderPackageUInt32, ``instLinearOrderPackageUInt64,
    ``String.instLinearOrderPackage, ``Char.instLinearOrderPackage,
    ``WellFounded.fixF, ``WellFounded.fixGraph_fixF,
    `instLawfulBCmpCompare_mathlib, `Sigma.eq, ``Std.Legacy.Range.forIn_eq_forIn_range']

/-- Exact module names whose axioms are permitted in the loading mode
`native`: the modules that declare the loading of a program whose
agreement with Lean is proved, which in that mode state each
definition's loading step as an axiom
(`Geb.Kernel.LoadCommand.declareLoading`): those `scripts/bootstrap.sh`
generates for the metalogic's program, a layer to a module. -/
def loadingAxiomModules : NameSet :=
  NameSet.ofList [`GebMirror.Metalogic.Load.Checker, `GebMirror.Metalogic.Load.Translation,
    `GebMirror.Metalogic.Load.Prover, `GebMirror.Metalogic.Load.Conversion,
    `GebMirror.Metalogic.Load.Tactics, `GebMirror.Metalogic.Load.Combinator,
    `GebMirror.Metalogic.Load.Printer, `GebMirror.Metalogic.Load.Affine,
    `GebMirror.Metalogic.Load.ProofHoles]

/-- Exact module names whose axioms are permitted in either loading
mode: the modules stating, by `evaluation_axiom`, the checks of the
developments of the internal language that certificates store, each a
Boolean Lean's evaluator decided, whose kernel reduction is out of reach
(`GebTests.Prototypes.FreeTopos.Certified.Basic`). -/
def evaluationAxiomModules : NameSet :=
  NameSet.ofList [`GebTests.Prototypes.FreeTopos.Certified.Weakening,
    `GebTests.Prototypes.FreeTopos.Certified.Substitution,
    `GebTests.Prototypes.FreeTopos.Certified.TreeCases,
    `GebTests.Prototypes.FreeTopos.Certified.Expansion,
    `GebTests.Prototypes.FreeTopos.Certified.Normalization,
    `GebTests.Prototypes.FreeTopos.Certified.Datatype,
    `GebTests.Prototypes.FreeTopos.Certified.DatatypeList,
    `GebTests.Prototypes.FreeTopos.Certified.DatatypeForms,
    `GebTests.Prototypes.FreeTopos.Certified.DatatypeDatum,
    `GebTests.Prototypes.FreeTopos.Certified.DatatypeCase,
    `GebTests.Prototypes.FreeTopos.Certified.DatatypeCata,
    `GebTests.Prototypes.FreeTopos.Certified.DatatypeCataClauses,
    `GebTests.Prototypes.FreeTopos.Certified.DatatypeCataChain,
    `GebTests.Prototypes.FreeTopos.Certified.DatatypeCataSound,
    `GebTests.Prototypes.FreeTopos.Certified.DatatypeCataCore,
    `GebTests.Prototypes.FreeTopos.Certified.DatatypeCataSrc,
    `GebTests.Prototypes.FreeTopos.Certified.DatatypeClosed,
    `GebTests.Prototypes.FreeTopos.Certified.DatatypeGenerated,
    `GebTests.Prototypes.FreeTopos.Certified.DatatypeProgram,
    `GebTests.Prototypes.FreeTopos.Certified.DatatypeProgramKinds,
    `GebTests.Prototypes.FreeTopos.Certified.DatatypeProgramData,
    `GebTests.Prototypes.FreeTopos.Certified.DatatypeProgramSound,
    `GebTests.Prototypes.FreeTopos.Certified.DatatypeAccepted,
    `GebTests.Prototypes.FreeTopos.Certified.DatatypeProgramTheory]

/-- Whether the environment variable `GEB_LOADING` selects the loading
mode `native`; the mode is `proof` when the variable is unset. -/
def nativeLoading : BaseIO Bool :=
  return (← IO.getEnv "GEB_LOADING") == some "native"

/-- The constants the type and value of `c` use. -/
def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.thmInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.axiomInfo v) => v.type.getUsedConstants
  | some (.ctorInfo v) => v.type.getUsedConstants
  | some (.recInfo v) => v.type.getUsedConstants
  | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
  | some (.quotInfo _) | none => #[]

/-- The axiom sets `collectAxiomsStopping` has computed in this process,
by constant, so that the closure of the imported libraries is walked
once per lint run. A cache holds results for one stop set. -/
initialize axiomsCache : IO.Ref (NameMap (Array Name)) ← IO.mkRef {}

/-- The axioms `c` depends on, as `Lean.collectAxioms` computes them,
except that collection does not descend into a constant of `stops`,
whose contribution is empty. Results are memoised in `cache`, which
must be used with one `stops` only. A constant the environment holds
as an axiom contributes itself when it is one, its statement walked
with the stops as any constant's is, and the axioms `lake collect-axioms` computes
for it, from the imported modules' private data, when it is an imported
theorem whose body an elaboration environment under the module system
does not load; a stop beneath such a body is not seen. -/
partial def collectAxiomsStopping (stops : NameSet) (cache : IO.Ref (NameMap (Array Name)))
    (c : Name) : CoreM (Array Name) := do
  if stops.contains c then return #[]
  if let some axs := (← cache.get).find? c then return axs
  -- A sentinel before the recursion, against the inductive/constructor cycle.
  cache.modify (·.insert c #[])
  let env ← getEnv
  let mut axs : NameSet := {}
  if let some (.axiomInfo _) := env.find? c then
    let recorded ← collectAxioms c (onUnresolved := .interactive)
    -- an axiom is among its own recorded axioms, and its statement is walked below with the
    -- stops; an imported theorem held as an axiom contributes its recorded axioms
    if recorded.contains c then axs := axs.insert c
    else for a in recorded do axs := axs.insert a
  for d in usedConstants env c do
    for a in ← collectAxiomsStopping stops cache d do axs := axs.insert a
  let result := axs.toArray
  cache.modify (·.insert c result)
  return result

/-- Permitted axioms for a declaration in module `mod`, given the
allowlist `allowed`: the standard set, plus `Classical.choice` exactly
when `mod` is allowlisted. -/
def permittedAxioms (allowed : NameSet) (mod : Name) : NameSet :=
  let extra := if allowed.contains mod then #[``Classical.choice] else #[]
  extra.foldl (·.insert ·) standardAxioms

/-- The elements of `used` not in the `permitted` set. -/
def offendingAxioms (permitted : NameSet) (used : Array Name) : Array Name :=
  used.filter (!permitted.contains ·)

/-- The defining module of `declName`, if resolvable. Returns `none`
when `getModuleIdxFor?` returns `none` (declaration in the current,
not-yet-imported module) or when the module index is out of range;
both cases route the declaration to the strict axiom set. -/
def moduleOf? (env : Environment) (declName : Name) : Option Name :=
  match env.getModuleIdxFor? declName with
  | some idx => env.header.moduleNames[idx.toNat]?
  | none => none

/-- Flags a declaration depending on an axiom outside its permitted
set. A declaration in a module listed in `classicalAllowedModules`
additionally permits `Classical.choice` (and only that); in the loading
mode `native`, every declaration additionally permits the axioms of the
modules of `loadingAxiomModules`, and in either mode those of the modules
of `evaluationAxiomModules`; every other axiom (`sorryAx`,
`Lean.ofReduceBool`, …) is forbidden everywhere. A declaration whose
module is unresolvable is held to the strict set. Collection stops at
`upstreamChoiceRoots`. -/
@[env_linter] def detectNonstandardAxiom : Batteries.Linter where
  test declName := do
    let env ← getEnv
    let mod := (moduleOf? env declName).getD .anonymous
    let permitted := permittedAxioms classicalAllowedModules mod
    let used ← collectAxiomsStopping upstreamChoiceRoots axiomsCache declName
    let native ← nativeLoading
    let loading (a : Name) : Bool :=
      native && ((moduleOf? env a).map loadingAxiomModules.contains).getD false
    let evaluated (a : Name) : Bool :=
      ((moduleOf? env a).map evaluationAxiomModules.contains).getD false
    let bad := (offendingAxioms permitted used).filter fun a ↦ !loading a && !evaluated a
    if bad.isEmpty then return none
    else return some m!"depends on non-standard axiom(s): {bad.toList}"
  noErrorsFound := "All declarations depend only on permitted axioms."
  errorsFound := "Declarations depend on non-standard axioms."
  isFast := true

/-- One entry of `docs/references.bib`: its category (`article`,
`book`, …), its citation key, and its fields by lower-cased name, the
values with braces and TeX markup removed. -/
structure BibEntry where
  /-- The entry type after `@`, lower-cased. -/
  category : String
  /-- The citation key. -/
  key : String
  /-- The fields, by lower-cased name. -/
  fields : Std.HashMap String String
deriving Inhabited

/-- The bibliography of the repository: the entries of
`docs/references.bib`, keyed by citation key. -/
abbrev Bibliography := Std.HashMap String BibEntry

/-- The bibliography file's path relative to the repository root. -/
def referencesBib : System.FilePath := "docs" / "references.bib"

/-- The combining mark of a TeX accent command: `\'` acute, `` \` ``
grave, `\"` diaeresis, `\^` circumflex, `\~` tilde. -/
def texAccent : Char → Option Char
  | '\'' => some '\u0301'
  | '`' => some '\u0300'
  | '"' => some '\u0308'
  | '^' => some '\u0302'
  | '~' => some '\u0303'
  | _ => none

/-- Removes TeX markup from a field value's characters: braces are
dropped, an accent command becomes its letter followed by the
combining mark, the name of any other command (`\url`, `\emph`) is
dropped leaving its argument, and a backslash before a non-letter is
dropped. -/
partial def cleanChars : List Char → List Char
  | [] => []
  | '{' :: cs | '}' :: cs => cleanChars cs
  | '\\' :: c :: cs =>
    if let some mark := texAccent c then
      match cs.dropWhile (· == '{') with
      | l :: rest => l :: mark :: cleanChars rest
      | [] => []
    else if c.isAlpha then cleanChars (cs.dropWhile Char.isAlpha)
    else c :: cleanChars cs
  | c :: cs => c :: cleanChars cs

/-- Collapses each whitespace run to one space and drops leading
and trailing whitespace. -/
partial def collapseSpace : List Char → List Char
  | [] => []
  | c :: cs =>
    if c.isWhitespace then
      match cs.dropWhile Char.isWhitespace with
      | [] => []
      | rest => ' ' :: collapseSpace rest
    else c :: collapseSpace cs

/-- A field value with TeX markup removed and whitespace runs
collapsed to one space. -/
def cleanValue (raw : List Char) : String :=
  String.ofList (collapseSpace (cleanChars raw) |>.dropWhile Char.isWhitespace)

/-- The characters inside a brace group whose opening brace has been
consumed, and the characters after its closing brace. -/
partial def braceGroup (cs : List Char) (depth : Nat := 1) (acc : List Char := []) :
    Except String (List Char × List Char) :=
  match cs with
  | [] => throw "unterminated brace group"
  | '{' :: rest => braceGroup rest (depth + 1) ('{' :: acc)
  | '}' :: rest =>
    if depth = 1 then pure (acc.reverse, rest) else braceGroup rest (depth - 1) ('}' :: acc)
  | c :: rest => braceGroup rest depth (c :: acc)

/-- The `name = {value}` fields of an entry whose key and comma have
been consumed, up to and including the entry's closing brace. A value
is a brace group or, as a month macro or a number is written, bare up
to the next comma or closing brace. -/
partial def parseFields (cs : List Char) (acc : Std.HashMap String String := {}) :
    Except String (Std.HashMap String String × List Char) := do
  let cs := cs.dropWhile fun c => c.isWhitespace || c == ','
  match cs with
  | [] => throw "unterminated entry"
  | '}' :: rest => pure (acc, rest)
  | _ =>
    let (name, cs) := cs.span fun c => c != '=' && !c.isWhitespace
    match cs.dropWhile Char.isWhitespace with
    | '=' :: cs =>
      match cs.dropWhile Char.isWhitespace with
      | '{' :: cs =>
        let (raw, rest) ← braceGroup cs
        parseFields rest (acc.insert (String.ofList name).toLower (cleanValue raw))
      | cs =>
        -- A bare value, as a month macro or a number is written.
        let (raw, rest) := cs.span fun c => c != ',' && c != '}'
        parseFields rest (acc.insert (String.ofList name).toLower (cleanValue raw))
    | _ => throw s!"expected '=' after field {String.ofList name}"

/-- The entries of a `.bib` file's characters; text outside an entry
is skipped, as BibTeX skips it. -/
partial def parseEntries (cs : List Char) (acc : Array BibEntry := #[]) :
    Except String (Array BibEntry) := do
  match cs with
  | [] => pure acc
  | '@' :: cs =>
    let (category, cs) := cs.span Char.isAlpha
    match cs.dropWhile Char.isWhitespace with
    | '{' :: cs =>
      let (key, cs) := cs.span fun c => c != ',' && c != '}'
      let (fields, rest) ← parseFields (cs.dropWhile (· == ','))
      let entry : BibEntry :=
        { category := (String.ofList category).toLower, key := cleanValue key, fields }
      parseEntries rest (acc.push entry)
    | _ => throw s!"expected '\{' after @{String.ofList category}"
  | _ :: cs => parseEntries cs acc

/-- Parses the text of a `.bib` file into a `Bibliography`. -/
def parseBibliography (contents : String) : Except String Bibliography := do
  let entries ← parseEntries contents.toList
  return entries.foldl (fun bib e => bib.insert e.key e) {}

/-- The nearest ancestor of `dir`, itself included, holding
`referencesBib`: the repository root, when `dir` is inside a
checkout. -/
partial def findRepositoryRoot (dir : System.FilePath) :
    IO (Option System.FilePath) := do
  if ← (dir / referencesBib).pathExists then return some dir
  match dir.parent with
  | some parent => findRepositoryRoot parent
  | none => return none

/-- Bibliographies already parsed in this process, by file path, each
with the modification time of the file it was parsed from, so that an
edit to the file is seen by a long-running process. -/
initialize bibliographyCache :
    IO.Ref (Std.HashMap String (IO.FS.SystemTime × Bibliography)) ← IO.mkRef {}

/-- The bibliography of the repository containing the source file
`file`, with the path it was read from. Parsed once per process and
re-read when the file's modification time changes. -/
def loadBibliography (file : System.FilePath) :
    IO (System.FilePath × Bibliography) := do
  let dir := (← IO.FS.realPath file).parent.getD "."
  let some root ← findRepositoryRoot dir
    | throw <| IO.userError s!"no {referencesBib} in any directory above {file}"
  let path := root / referencesBib
  let modified := (← path.metadata).modified
  if let some (stamp, bib) := (← bibliographyCache.get)[path.toString]? then
    if stamp == modified then return (path, bib)
  match parseBibliography (← IO.FS.readFile path) with
  | .ok bib =>
    bibliographyCache.modify (·.insert path.toString (modified, bib))
    return (path, bib)
  | .error e => throw <| IO.userError s!"{path}: {e}"

/-- The names of an `author` or `editor` field, each in `First Last`
order. -/
def BibEntry.names (s : String) : Array String :=
  (s.splitOn " and ").toArray.map fun n =>
    match n.splitOn ", " with
    | [last, first] => s!"{first} {last}"
    | _ => n

/-- The venue of an entry: the first of its `journal`, `booktitle`,
`publisher`, `institution`, `school` and `howpublished` fields. -/
def BibEntry.venue (e : BibEntry) : Option String :=
  ["journal", "booktitle", "publisher", "institution", "school", "howpublished"].findSome?
    (e.fields[·]?)

/-- The link of an entry: its `url`, else its `doi` resolved at
doi.org, else its `eprint` at arXiv. -/
def BibEntry.link (e : BibEntry) : Option String :=
  e.fields["url"]? <|> (e.fields["doi"]?.map (s!"https://doi.org/{·}"))
    <|> (e.fields["eprint"]?.map (s!"https://arxiv.org/abs/{·}"))

open Lean.Doc in
/-- The formatted entry as docstring inlines: authors and year, the
title in quotation marks, the venue emphasised with volume, number and
pages, the link, and the `note` field. -/
def BibEntry.formatted (e : BibEntry) : Array (Inline ElabInline) := Id.run do
  let get n := e.fields[n]?
  let authors := (get "author" <|> get "editor").map (BibEntry.names ·) |>.getD #[]
  let byline := if authors.isEmpty then e.key else ", ".intercalate authors.toList
  let year := (get "year").map (s!" ({·})") |>.getD ""
  let mut out := #[.text s!"{byline}{year}. "]
  if let some title := get "title" then out := out.push (.text s!"“{title}”. ")
  if let some venue := e.venue then
    let volume := (get "volume").map (" " ++ ·) |>.getD ""
    let number := (get "number").map (s!"({·})") |>.getD ""
    let pages := (get "pages").map (s!", pp. {·.replace "--" "–"}") |>.getD ""
    out := out ++ #[.emph #[.text venue], .text s!"{volume}{number}{pages}. "]
  if let some url := e.link then out := out ++ #[.link #[.text url] url, .text ". "]
  if let some note := get "note" then out := out.push (.text s!"{note}.")
  return out

open Lean.Doc

/-- The `{citeKey}` docstring role: ``{citeKey}`Key` `` names an entry of
`docs/references.bib` by its citation key, which must exist, and
renders as a footnote whose summary is the key and whose body is the
formatted entry. `scripts/extract-pr.sh` converts it to mathlib's bare
`[Key]` form at extraction. Declared at the root namespace, since a
role name is resolved as a constant is, so that ``{citeKey}`Key` ``
resolves in a module that opens nothing. The name is distinct from
that of mathlib's role `cite` (`Mathlib.Util.VersoRoles`), also at the
root namespace and imported by every mathlib module, which takes the
key as a string argument with the text to render and reports an
unknown key as a warning. -/
@[doc_role]
def _root_.citeKey (xs : TSyntaxArray ``Parser.inline) : DocM (Inline ElabInline) := do
  let key ← onlyCode xs
  let (path, bib) ← loadBibliography (← getFileName)
  let some entry := bib[key.getVersoCode]?
    | throwErrorAt key m!"unknown citation key `{key.getVersoCode}`: not in {path}"
  return .footnote key.getVersoCode entry.formatted

end GebMeta
