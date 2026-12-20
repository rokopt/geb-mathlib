/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import VersoManual
public import GebManual.Geb
public import GebManual.Bibliography

/-! # The first Geb authoring milestone

A documented program, its statement and proof script, their durable encodings, and the record
from which the program and its checked certificate can be reproduced.
-/

open Verso.Genre Manual
open GebManual.Geb

#doc (Manual) "Writing a first Geb development" =>
%%%
tag := "first-authoring"
%%%

The development under `examples/authoring/` is a small program written
and proved in Geb. Its manifest chooses edition `0` and the source,
annotation and prose profiles. The statements and proof scripts live in
`Pair.proofs.geb`; the computational definitions live in `Pair.geb` and
`Lists.geb`.
The commands below compile the program, check the examples in its notes,
produce a certificate and replay it. This chapter includes the files
directly, checks their prose and references, and replays their certificate
while it builds.

# The development

{gebProgram "examples/authoring/pair.manifest" "Pair.proofs.geb" "record/pair.cert"}

The first theorem equates two closed functions, including their
abstractions; the second states the same equality at every pair of
arguments, and the example in the note separately checks one evaluation.
The others use a hypothesis, induction on a list, and an earlier theorem.
There is no Lean source belonging to this development.

# Running it

From the repository root:

```
lake build geb-author geb-defs
lake exe geb-author compile examples/authoring/pair.manifest /tmp/pair.img
lake exe geb-defs /tmp/pair.img /tmp/pair.defs
lake exe geb-author prove examples/authoring/pair.manifest \
  examples/authoring/Pair.proofs.geb /tmp/pair.cert
lake exe geb-author replay examples/authoring/pair.manifest \
  examples/authoring/Pair.proofs.geb /tmp/pair.cert
```

`compile` checks every example before writing the image. An example's two
expressions use fully qualified definition names and must return trees;
it evaluates both and compares their results. `prove` runs the script in
the prover written in Geb, checks the
result with the checker written in Geb, and replays it before writing the
certificate. A rejected input leaves an existing output in place. A program
the compiler rejects is reported at the line and column of the declaration
concerned, and a theorem whose statement or script does not read at the
theorem's name, as `FILE:LINE:COLUMN: error: MESSAGE`. A script that does
not prove its theorem is reported at each of its steps that fails, with the
goal of that step ({ref "proof-holes"}[Holes and goals]).

`prove` and `check` search for every theorem's derivation at each run
unless they are given a directory of caches
({ref "proof-cache"}[The cache of a development]).

`replay` checks the saved derivations against the source statements and
their names. A theorem's derivation, here and below, is its certificate of
the checker with a step of conversion: the derivation of the internal
language's rules in which a reduction a script performs, where its own
derivation has more nodes than the prover's bound, is one step naming the
reduction's rules and budget, which a check computes again.
`replay` performs no proof search. Reducing `normalize`'s budget
to zero can make `prove` fail while `replay` continues to accept the saved
certificate, whose steps keep the budgets they were found with. Changing
the statement, its name, the program, or its
profile prevents that reuse. Comments and notes may change while the
compiled program stays the same; examples are checked again on replay.
A certificate of the program as it was before a change is carried to the
program after it by `transport`
({ref "proof-cache"}[The cache of a development]).

# The proof-source profile

A proof document is `(proofs V THEOREM…)`, its version `V` a numeral from `0` through `13`,
with one or more theorems of distinct names, each
`(theorem NAME STATEMENT (by SCRIPT))`.
Version `9` adds `(machine FUEL RULE…)` for equations. The environment machine reduces both
sides within the given recursion depth, including under abstractions and in fold steps. It unfolds
the translation library and the program's definitions. An optional first rule
`(folded NAME…)` keeps the listed definitions opaque. The remaining rules name rewrites at the
roots of normal forms, including hypotheses and earlier theorems. The certificate joins the
two machine steps when their results agree. For example,
`(theorem product (equal (mul 127 127) 16129) (by (machine 256)))` proves a closed computation.
Version `10` adds `(literals)`. For example,
`(theorem product (equal (mul 127 127) 16129) (by (literals)))`
evaluates the labels of the two leaves and proves their product by a literal step.
The certificate contains the proofs of the arithmetic equations and their readiness declaration
after the connectives' rules. Replay checks that prefix before the first user theorem.
Version `11` adds `(lazy FUEL RULE…)` for equations. Up to `FUEL` times for each side, it
reduces the side, from the form last reached, to its weak head normal form, normalizes the datum
of the fold that form is blocked on, and, where that normal form is closed and differs from the
datum, cuts in their equation as a hypothesis, which the rules then include, so that the fold
selects its case before its cases are reduced. It then joins the sides' normal forms. A
conditional whose test a hypothesis decides is thus reduced without reducing the branch it does
not select (`Geb.FreeTopos.Tactics.byLazy`).
Version `12` lets `member-cases` specialize additional named hypotheses at each constructor
({ref "member-cases"}[The case analysis of a member of a datatype]).
Version `13` adds theorems about a module with parameters
({ref "module-theorems"}[Theorems about a module]).
Version `1` reads:

```
STATEMENT ::= (forall ((x A) …) PROPOSITION) | PROPOSITION
PROPOSITION ::= (implies (h EQUATION) … EQUATION) | EQUATION
EQUATION ::= (equal TERM TERM)
SCRIPT ::= (normalize FUEL RULE…) | (reduce DEPTH RULE…)
         | (auto DEPTH SPLITS RULE…) | (extensionality x SCRIPT)
         | (induction x (y ys ih) SCRIPT SCRIPT)
         | (cases x (y ys) SCRIPT SCRIPT)
         | (reduce-hypotheses DEPTH (h …) SCRIPT)
DEPTH ::= head | weak | open | full
```

A type `A` is a type of the kernel: `T`, `Unit`, `(Prod A B)`,
`(Arrow A B)` or `(List A)`. A term is a term of the kernel, read by the Geb
reader in the scope of the bound variables, innermost last, with the
program's definitions under their qualified names; its translation into the
metalogic is that of the program's definitions. The two sides of an
equation have one type. The bound variables and the hypotheses are named
by atoms that are neither numerals nor reserved, distinct from one another,
from the program's definitions and from the theorems.

A script proves the equation of its goal in the goal's context and under
its hypotheses. `normalize` normalizes both sides within a budget,
unfolding definitions and computing applications of abstractions, the
components of pairs, the folds of lists and trees at their constructions,
the case analysis of a coproduct at its injections and the element of the
terminal type. `reduce` reduces both sides to a depth, the weak
head normal form, the weak normal form, the normal form but for the starts
and steps of folds, or the normal form, and `auto` reduces to a depth and
splits a list or coproduct variable on which the reduction is stuck, up to a number of
times, using the instances of the hypotheses. A rule names a hypothesis or
an earlier theorem, which each of these then rewrites by. `extensionality`
proves an equation of functions by that of their applications to a new
variable `x`. `induction` proves an equation by induction on its innermost
variable, of a list type: at the empty list, and at the list of a head `y`
and a tail `ys`, under the induction hypothesis `ih`. `cases` proves it by
the case analysis of any list variable, the variable kept in the context
and its cases named. `reduce-hypotheses` reduces the named hypotheses to a
depth, so that a rule rewrites by their reduced forms. The tactics
introduce no names but those a script writes, so a script names every
variable and hypothesis it refers to. These are the tactics of
`bootstrap/free-topos/tactics.geb` and `bootstrap/free-topos/prove.geb`,
`Geb.FreeTopos.Tactics` in Lean.

The reductions rewrite a term once its head is reduced, so a theorem's
left side as written rarely occurs in a reduced goal. In version `1` each
theorem is therefore followed in the certificate by its companion: the
theorem with its sides in weak normal form, derived from it at its own
variables and hypotheses, and a rule naming the theorem rewrites by its
companion.

Version `0` admits only theorems `(theorem NAME (equal LEFT RIGHT)
(by (normalize FUEL)))` whose sides are the names of definitions. It reads
their statements as version `1` does, and its normalization unfolds
definitions and computes applications of abstractions and the components
of pairs alone, so a document of either version keeps its meaning. It
cites no theorem, so its certificate saves no companion and has the format
`geb-proof/v1`, whose certificates therefore still replay; version `1`
writes `geb-proof/v2`, version `2` `geb-proof/v3`, version `3`
`geb-proof/v4`, version `4` `geb-proof/v5`, version `5` `geb-proof/v6`,
version `6` `geb-proof/v7`, version `7` `geb-proof/v8`, version `8`
`geb-proof/v9`, version `9` `geb-proof/v10`, version `10` `geb-proof/v11`, version `11`
`geb-proof/v12`, version `12` `geb-proof/v13` and version `13` `geb-proof/v14`. An unknown or
unbound
name, a name declared twice,
a malformed form, an unsupported version, a false equation or an
unsuccessful search is rejected. Failure of a bounded search does not establish that the
statement is false.

The types and terms of these statements are the kernel's, in which a value
of a datatype is a tree. Version `7` states theorems over the datatype
language ({ref "typed-statements"}[Statements over the datatype language]).
The statement reader and the script interpreter are in
`bootstrap/authoring.geb`; they add no rule to the metalogic.

# Statements over the internal language
%%%
tag := "internal-statements"
%%%

Version `2` reads what version `1` reads, and adds the program a document
names and the documents it cites, statements over the metalogic's internal
language in object variables, rules at objects, and the tactics of trees
and coproducts:

```
DOCUMENT ::= (proofs 2 HEADER… THEOREM…)
HEADER ::= (program NAME) | (import PATH)
STATEMENT ::= … | (internal (X…) QUANTIFIED)
QUANTIFIED ::= (forall ((x TYPE) …) PROPOSITION) | PROPOSITION
TYPE ::= T | Unit | (Prod TYPE TYPE) | (Arrow TYPE TYPE) | (List TYPE)
       | Bit | Bits | Omega | (Sum TYPE TYPE) | (Rose TYPE) | X
ITERM ::= x | NAME | unit | (pair ITERM ITERM) | (fst ITERM) | (snd ITERM)
        | (lam ((x TYPE) …) ITERM) | (ITERM ITERM…) | (equal ITERM ITERM)
        | (nil TYPE) | (cons TYPE ITERM ITERM) | (node TYPE ITERM)
        | (inl TYPE TYPE ITERM) | (inr TYPE TYPE ITERM)
        | (case TYPE TYPE TYPE ITERM)
        | (list-rec ITERM (y r) ITERM ITERM)
        | (rose-rec TYPE (n) ITERM ITERM)
        | (lib NAME TYPE… ITERM…) | (kernel TERM)
RULE ::= … | (NAME TYPE…)
SCRIPT ::= … | (fold-induction x (y r) ITERM FUEL RULE…)
         | (tree-fold-induction x (l rs) ITERM FUEL RULE…)
         | (sum-cases x (y) SCRIPT SCRIPT)
         | (tree-cases x (l cs) NAME SCRIPT)
         | (auto-trees DEPTH SPLITS NAME RULE…)
         | (generalize (y TYPE) ITERM SCRIPT)
         | (pointwise NAME DEPTH RULE…)
         | (mask-rewrite TYPE TYPE NAME LEMMA (ITERM…)
             ITERM ITERM ITERM ITERM ITERM ITERM)
LEMMA ::= NAME | (NAME TYPE…)
```

A statement `(internal (X…) Q)` binds the object variables `X…`, and `Q` has
the form of a statement of version `1` with the types and terms of the
internal language, an equation's sides `ITERM`s of one type. A type is the
translation of a kernel type, `T` the rose trees over the bitstrings and
`Unit`, `Prod`, `Arrow` and `List` the terminal object, products,
exponentials and list objects; the bits, `Bit`, which is `(Sum Unit Unit)`;
the bitstrings, `Bits`, which is `(List Bit)`; the truth values, `Omega`; a
coproduct; the rose trees over a type of labels, `T` being `(Rose Bits)`; or
an object variable.

A term of the internal language is a variable; a definition of the program by
its qualified name, at its translated type; the element `unit` of the
terminal type; a pair or a component; an abstraction; an application, the
function before its arguments; an equation, of the type `Omega`; or one of
the forms below. Each form carries the types that the internal language does
not infer.

* `(nil A)` is the empty list of `A`, and `(cons A h t)` the list of a head
  before a list.
* `(node A p)` is the tree of the pair `p` of a label of `A` and a list of
  trees.
* `(inl A B t)` and `(inr A B t)` are the injections into `(Sum A B)`, and
  `(case A B C p)` the function from `(Sum A B)` to `C` of the pair `p` of a
  function from `A` and one from `B`.
* `(list-rec z (y r) s l)` is the fold of the list `l`: `z` at the empty
  list, and at a head `y` before a list the term `s`, in which `r` is the
  fold's value at that list.
* `(rose-rec C (n) s t)` is the fold of the tree `t` into `C`: at a node the
  term `s`, in which `n` is the pair of the node's label and the list of the
  fold's values at its children.
* `(lib NAME A… t…)` applies a definition of the translation's library, with
  an object for each of its object parameters before its arguments. The
  names are `bnil`, `b0`, `b1`, `lab`, `unnode`, `children`, `cond`, `tail`,
  `headD`, `lcase`, `isNil`, `succ`, `length`, `pred`, `dbl`, `add`, `cmp`,
  `ltB`, `eqB`, `subE`, `sub`, `mul`, `divMod`, `log2`, `iter`, `mapApp`,
  `and`, `allZip` and `equal`, those of `Geb.FreeTopos.Translation.D`.
* `(kernel t)` is a term of the kernel, read and translated as version `1`
  reads a statement's terms, in the variables whose types are kernel types.

The names `inl`, `inr`, `case`, `list-rec`, `rose-rec`, `lib` and `kernel`
head these forms wherever a term of the internal language is read, and no
variable of an internal statement or of a script of version `2` takes one.
The terms a script writes are terms of the internal language. A statement of
either kind is rejected unless its sides have one type in its context.

A rule `(NAME A…)` rewrites by an earlier theorem in object variables at the
objects `A…`. The tactics added:

* `fold-induction` proves the goal by induction on its innermost variable
  `x`, a list, in the form of the uniqueness of a fold: the sides are equal
  at the empty list, and each side at a head `y` before a list is the step,
  in which `r` is that side's value at the list, each of the three by
  normalization within the budget.
* `tree-fold-induction` proves a goal whose one variable `x` is a tree by the
  uniqueness of the tree's fold: each side at the node of a label `l` is the
  step, in which `rs` is the list of that side's values at the children,
  each by normalization within the budget.
* `sum-cases` proves the goal at each injection of a new variable `y` for a
  variable of a coproduct, a bit among them, and `tree-cases` at the node of
  a new label `l` and children `cs` for a variable of the trees; `NAME` is
  the theorem that a tree is the node of its unfolding.
* `auto-trees` reduces to a depth and splits the list, coproduct or tree
  variable the reduction is stuck on, as `auto` does for lists and
  coproducts, with that theorem.
* `generalize` proves the goal with a new variable `y` for the occurrences of
  a term.
* `pointwise` proves an equation from the earlier theorem `NAME` that equates
  two functions: the goal's sides and the applications of the theorem's
  sides to the goal's innermost variable have the same normal forms at the
  depth.
* `mask-rewrite A B ABSORB LEMMA (t…) c d x x' z y` proves that the
  conditional on the test `c` between `y` and `d`, of the type `A`, is the
  conditional between `y` with `x'` for the occurrences of `x`, of the type
  `B`, and `d`. `LEMMA`, at its objects and at the terms `t…` for its
  variables, equates the conditionals on `c` between `x` and `z` and between
  `x'` and `z`, and `ABSORB` is the theorem that inside the branch a test
  selects, a conditional on the same test is its first branch.

The tactics that cite a theorem by `NAME`, and a `LEMMA`, cite it as stated,
where a rule rewrites by its companion. `fold-induction` is
`Geb.FreeTopos.Internal.byListInd` and `tree-fold-induction`
`Geb.FreeTopos.Internal.byRoseInd`; the others but `pointwise` are tactics of
`Geb.FreeTopos.Tactics`, and `pointwise` composes the derivation of the Lean
developments' pointwise lemmas in `bootstrap/authoring.geb`.

A form `(import PATH)` names a proof document whose theorems the document
cites, by a path as a manifest's source is, relative to the document's own
directory. A development is the documents a document imports, and those they
import, each read once and before the documents importing it, followed by
the document; an imported document is of version `1` or `2`. The theorems of
a development are one list: their names are distinct, a theorem cites those
before it, and the certificate holds the declarations of the imported
theorems before the document's own, so that it replays from the documents
alone and a change to an imported statement prevents its reuse.

A form `(program NAME)` names the program a document is proved against
where the command gives no manifest: the manifest whose program has that
name in the document's directory, or else in the nearest directory above
it that holds one, a directory holding several being rejected. A document
names no more than one program, and a manifest the command gives takes the
place of the program named. Only the document proved is consulted: the
documents it imports are read against its program, whatever they name, so
that a document that holds in every program names none, and a development
is proved again in a larger program by a document that imports it.

```
lake exe geb-author prove PROOFS CERTIFICATE
lake exe geb-author replay PROOFS CERTIFICATE
lake exe geb-author check FILE
```

`check` writes nothing. It proves a proof document, a file holding a form
`(proofs V …)`, against the program it names, and compiles any other file
as a source of a program, with the sources that the nearest manifest
listing it lists before it; an editor runs it on the file being edited.

The documents under `bootstrap/proofs/` state and prove in this profile the
development of `GebTests/Prototypes/FreeTopos/TreeCases.lean`, whose
statements are Lean values and whose scripts are Lean code, about the program
of `bootstrap/expansion.manifest`: `trees.proofs.geb` the lemmas on the
unfolding of trees, which hold in every program and name none, and
`tree-cases.proofs.geb`, which names the program `expansion` and imports
it, the conditional lemmas, the
soundness of the equality of bitstrings, the rewriting under a test, and that
a tree the reader names by the atom of the head of a definition's form is
that atom. Each theorem is stated as it is written and followed by its
companion, where the Lean development states a lemma's sides in the normal
form it computes. The lemma that the fold of the case analysis of lists
rebuilds its list is among those of `trees.proofs.geb`.

```
lake exe geb-author prove bootstrap/proofs/tree-cases.proofs.geb \
  /tmp/tree-cases.cert
lake exe geb-author replay bootstrap/proofs/tree-cases.proofs.geb \
  /tmp/tree-cases.cert
```

# Hypotheses and implications
%%%
tag := "hypothesis-scripts"
%%%

Version `3` reads what version `2` reads, and adds truth and implication to
the terms of the internal language, and the tactics of the induction on
trees with the hypothesis at each child, of the instances of a hypothesis,
of implications, of the alternative of two scripts and of the case analysis
of a bitstring to a number of bits:

```
DOCUMENT ::= (proofs 3 HEADER… THEOREM…)
ITERM ::= … | true | (implies ITERM ITERM)
SCRIPT ::= … | (tree-induction x (l cs ih) SCRIPT)
         | (child-hypotheses DEPTH h (CHILD…) SCRIPT)
         | (instances DEPTH h (INSTANCE…) SCRIPT)
         | (assume h SCRIPT)
         | (modus-ponens h (h…) SCRIPT)
         | (revert-cases h x (y ys) SCRIPT SCRIPT)
         | (first SCRIPT SCRIPT)
         | (bits-cases x BITS SCRIPT)
CHILD ::= (INSTANCE…)
INSTANCE ::= (h ITERM…)
```

Truth and implication are connectives of `Geb.FreeTopos.Internal.Logic`,
definitions of the internal language in terms of equality: `true` is the
equality of the element of the terminal type with itself, and
`(implies p q)`, of two terms of the type `Omega`, the equality of the
conjunction of `p` and `q` with `p`, a conjunction being the equality of the
pair of its formulas with the pair of truths. The three definitions follow
the program's among the definitions a development of version `3` is checked
with, and their rules, each with its derivation, are the first declarations
of its certificate, where the tactics of implications cite them
(`bootstrap/free-topos/logic.geb`). A statement is an equation, so a theorem
that an implication holds equates it with `true`. The names `true` and
`implies` are read so wherever version `3` reads a term of the internal
language, and no variable of an internal statement or of a script of version
`3` takes one.

The tactics added:

* `tree-induction` proves a goal without hypotheses by induction on its
  innermost variable `x`, a tree: the goal at the node of a label `l` and
  children `cs`, under the induction hypothesis `ih`. The hypothesis is one
  equation, of the list of the goal's formulas at the children with the list
  of as many truths. Where `x` has the kernel's type of trees, `cs` has the
  kernel's type of lists of trees.
* `child-hypotheses` brings the induction hypothesis `h` to the first
  children, as many as the `CHILD`s, of a list of children that is a
  construction to that number, as `revert-cases` leaves it. For each `CHILD`
  in order, the goal's formula at the child of that position is cut in, and
  each `INSTANCE` names its instance at the terms `t…`: the equation of the
  applications of the formula's two sides, functions, to the terms, reduced
  to the depth. An `INSTANCE` without terms names the formula.
* `instances` names so the instances of a hypothesis `h` that equates two
  functions.
* `assume` proves a goal whose sides reduce, at their heads, to the
  implication of an equation and to `true`, by the proof of the equation
  under the antecedent, named `h`.
* `modus-ponens` takes hypotheses `h…` that each equate with `true` an
  implication whose antecedent is the hypothesis `h`, and gives each name to
  the implication's conclusion, cut in.
* `revert-cases` proves the goal by the case analysis of a list variable `x`
  that the hypothesis `h` mentions: at the empty list, and at a head `y`
  before a list `ys`, under `h` at each. The implication of the goal by `h`
  is proved for every list by induction, and the goal follows from it at
  `x`.
* `first` proves the goal by its first script or, where that script does not
  prove it, by its second.
* `bits-cases` proves the goal by the case analysis of a variable `x` of the
  bitstrings to the number `BITS` of bits: at each bitstring of fewer bits,
  and at each bitstring of that number of bits before a bitstring, every
  case by the one script. Each bit of a case adds three variables, the head
  of a bitstring, the bitstring after it and the element of the head's
  injection, and one hypothesis, the goal at the bitstring after the head,
  none of them named. The script is read once for each number of bits, in
  the variables and hypotheses of the cases of that number, so that it
  cites those of the goal and those its own tactics name.

A hypothesis that a tactic reduces, or replaces by its conclusion or its
case, keeps its name, and the hypotheses a tactic cuts in besides are cited
by no name. `tree-induction` is `Geb.FreeTopos.Internal.byRoseIndHyp`, and
the others but the last two `withChildHyps`, `withInsts`, `byImpI`,
`withImpElim` and `revertCase` of `Geb.FreeTopos.Tactics`, by which the Lean
developments prove that weakening and substitution preserve types.
`bits-cases` composes the case analyses of a list and of a coproduct as
`Geb.FreeTopos.Tactics.byBits` does, and with `first` one script proves the
cases of a label's bits that differ in what proves them, as those
developments' proofs at a construction do.

`scripts/tests/test-proof-scripts.sh` proves with them, among other
theorems, that the fold of a tree that keeps the first child alone at each
node gives at its own result that result, a goal in the one variable `t`:

```
(tree-induction t (l cs ih)
  (revert-cases ih cs (c ys) (reduce full)
    (child-hypotheses weak ih (((hc))) (reduce full hc))))
```

At a node without children both sides reduce to the node. At a first child
`c` before the children `ys`, `hc` names the goal at `c`, the formula of
`ih` at the first child, taken at no arguments, and both sides reduce to the
node of the fold at `c` once `hc` rewrites.

A document of version `3` imports documents of versions `1` to `3`, and no
document imports one of a later version, whose certificate is laid out
otherwise.

# Abbreviations, folds and searches
%%%
tag := "development-scripts"
%%%

Version `3` reads, besides, abbreviations, the normal form of a theorem's
companion, rules that keep definitions folded, and the tactics that the
developments by induction on trees compose:

```
DOCUMENT ::= (proofs 3 HEADER… FORM…)
FORM ::= THEOREM | (abbreviation NAME ITEM…)
THEOREM ::= (theorem NAME STATEMENT (by SCRIPT))
          | (theorem NAME STATEMENT (by SCRIPT) (normal DEPTH RULE…))
RULE ::= … | (folded DEFINITION…)
DEFINITION ::= NAME | (lib NAME)
SCRIPT ::= … | (with-rules (RULE…) SCRIPT)
         | (fold-uniqueness x (y ys r) ITERM SCRIPT SCRIPT)
         | (tree-fold-uniqueness x (l cs rs) ITERM SCRIPT)
         | (instance LEMMA (ITERM…) (ITERM…) DEPTH RULE…)
         | (have h LEMMA (ITERM…) (ITERM…) SCRIPT)
         | (congruence h (g (z TYPE) ITERM) SCRIPT)
         | (holds h (g) SCRIPT)
         | (reduced DEPTH SCRIPT)
         | (succ-pred NAME SCRIPT)
         | (test-cases (NAME ARGUMENT…) ROUNDS NAME SCRIPT SCRIPT)
         | (mask-hypotheses NAME NAME ROUNDS SCRIPT)
         | (auto-conditions SPLITS NAME RULE…)
         | (bits-cases x BITS SCRIPT LABELLED…)
LABELLED ::= (LABEL…) SCRIPT
ARGUMENT ::= any | ITERM
```

An abbreviation `(abbreviation NAME ITEM…)` names one or more items, each
any form. In the forms after it in its document, the atom `NAME` in a list
stands for the items in its place, as they are written, the abbreviations
before it expanded in them; so it names a type, a term, part of a script,
or several rules. An abbreviation states nothing: the theorems of a
document are those of its forms with the abbreviations expanded, a
certificate holds none, and the names in an item are read where the item
stands, so that an item may mention a variable that each of its places
binds. An abbreviation is of its document alone, and a document that
imports another declares its own.

A theorem's companion is the theorem with its sides in weak normal form.
The form `(normal DEPTH RULE…)` after a theorem's script gives its
companion another: its sides reduced to the depth, rewriting by the rules,
which name the statement's hypotheses and the theorems before it. A lemma is
so stated as its source writes it and rewrites as the reduction that cites
it presents its left side, where the Lean developments compute a lemma's
statement by that reduction.

A rule `(folded DEFINITION…)` names definitions that a reduction keeps
folded, those of the program by their names and those of the translation's
library as `(lib NAME)`; the reduction unfolds every other. `with-rules`
proves the goal by its script with the rules before the language's and the
unfolding of the definitions, in place of the rules that a script around it
gives, so that each reduction of the script, those of the hypotheses and of
their instances among them, rewrites by them; a rule that a tactic of the
script names precedes them.

The tactics added:

* `fold-uniqueness` proves the goal by induction on its innermost variable
  `x`, a list, in the form of the uniqueness of a fold, as `fold-induction`
  does, each premise by a script: the first script proves the equation of
  the sides at the empty list, and the second, for each side, that the side
  at a head `y` before a list `ys` is the step, in which `r` is that side
  at `ys`.
* `tree-fold-uniqueness` proves a goal whose one variable `x` is a tree by
  the uniqueness of the tree's fold, as `tree-fold-induction` does: its
  script proves, for each side, that the side at the node of a label `l`
  and children `cs` is the step, in which `rs` is the list of that side at
  the children.
* `instance` proves a goal whose sides have, at the depth and with the
  rules, the normal forms of the sides of `LEMMA`, which equates two
  functions, at its objects and at the first terms for its variables,
  applied to the second terms. `pointwise` is the instance at a theorem's
  own variables, applied to the goal's innermost.
* `have` proves the goal under a hypothesis `h` cut in: the equation of the
  sides of `LEMMA` at its objects and at the first terms for its variables,
  applied to the second terms, as they are stated.
* `congruence` proves the goal under a hypothesis `g` cut in: the equation
  of the applications, to the two sides of the hypothesis `h`, of the
  function of `z` that the term is.
* `holds` proves the goal under a hypothesis `g` cut in: the left side of
  the hypothesis `h`, an equation whose right side is the equation of a
  term with itself.
* `reduced` proves the goal by its script's proof of the equation of the
  sides' normal forms at the depth.
* `succ-pred` proves an equation of two applications by its script's proof
  of it with each argument replaced by the left side, at the two innermost
  variables, of the theorem `NAME`, which equates the successor of the
  predecessor of a bit before a bitstring with that bitstring.
* `test-cases` analyses the values of tests to a number of rounds. The
  sides are reduced to weak normal form, and the first of their subterms,
  outside binders and folds, that applies the definition `NAME` of the
  program to arguments, each any term, written `any`, or the term given, is
  generalized to a tree, the value of a test. The tree is split to a node,
  and its label to the empty bitstring, where the test is false and the
  search repeats, and to a bit before a bitstring, where it is true and the
  first script proves the goal. Where no such subterm occurs, or the rounds
  are spent, the second script proves it. The theorem `NAME` is that a tree
  is the node of its unfolding.
* `mask-hypotheses` rewrites under masks to a number of rounds. The sides
  are reduced to weak normal form; where a conditional among their subterms
  has a test under which a hypothesis rewrites a term of its first branch,
  the equation of the conditional with the one rewritten is cut in and
  rewrites, and the search repeats. The script then proves the goal with
  the equations cut in before the rules. The theorems named are that inside
  the branch a test selects, a conditional on the test is its first branch,
  and that a conditional between two terms of one value is that value.
* `auto-conditions` reduces to weak normal form and splits the list,
  coproduct or tree variable that the reduction, or the test of a
  conditional kept folded, is stuck on, up to a number of times; the
  theorem `NAME` is that a tree is the node of its unfolding.
* `bits-cases` takes, after its script, scripts for the bitstrings of
  labels: at the bitstring of each label listed before a script, a numeral
  of fewer bits than `BITS`, that script proves the goal in place of the
  first. A script is read at each number of bits it proves at.

The scripts of `test-cases` and `mask-hypotheses` are read at each number
of rounds, in the variables and hypotheses the rounds add, none of them
named. The tactics are `byRoseIndWith`, `bySuccPred`, `byNF`, `byMaskSubs`
and `byAutoC` of `Geb.FreeTopos.Tactics`, and the derivations that the Lean
developments compose where they cut in an instance, a congruence or a
formula, which `bootstrap/authoring.geb` composes. A rule that names a
theorem is tried only where the root of its companion's left side occurs.

The documents `weakening-lemmas.proofs.geb`, `weakening.proofs.geb`,
`substitution.proofs.geb` and `expansion.proofs.geb` under `bootstrap/proofs/`
state and prove with them
the developments of `GebTests/Prototypes/FreeTopos/Weakening.lean`,
`Substitution.lean` and `Expansion.lean`: that weakening and substitution
preserve the types the kernel's type checker infers, about the program of
`bootstrap/weakening.manifest`, the theorem of weakening in a document that
imports its lemmas', which the developments citing the lemmas alone import, and
the substitution's importing the theorem's; and that the
expansion of the datatype language is the identity on a program of kernel
forms, about the program of `bootstrap/kernel-forms.manifest`, whose module
`bootstrap/proofs/kernel-forms.geb` defines the predicates of kernel
expressions and forms and the two sides of each statement. A lemma's
companion is the theorem the Lean development states, node for node, but for
the lemmas that equate functions, which are cited as stated. A lemma about
a fold of the type checker, of the traversal or of the expansion states the
fold as the reduction presents it: the rose tree's fold that the kernel's
fold translates to, applied to the kernel's step, which the document writes
out as the source does, since no definition of the source names it. The
proof at a construction is chosen by the label, as the Lean developments
choose it:

```
(tree-induction t (l cs ih)
  (with-rules (typing-rules nth-weaken)
    (bits-cases l 5 by-reduction
      (8 13 14) (revert-cases ih cs (a as) by-reduction …)
      (9 10 12 20) …
      (16) …)))
```

`scripts/proofs.sh` proves and replays the developments, each document that
no other imports with those it imports. Their searches take from minutes to
two hours compiled, so `slow-checks.yml` runs the script, and
`scripts/tests/test-proof-scripts.sh` proves the development of
`tree-cases.proofs.geb` and exercises each form on the example.

# Holes and goals
%%%
tag := "proof-holes"
%%%

In version `3` a hole stands where a script stands:

```
SCRIPT ::= … | ?NAME
```

`?NAME` is the authoring spelling of the form `(hole NAME)`, which the
strict encodings write. A hole proves nothing. A document with a hole is
not proved: `prove` and `check` report the hole where it is written, with
its goal, and write no certificate. For the document

```
(proofs 3 (program pair)
  (theorem append-nil (forall ((xs (List T))) (equal (Lists.append xs (nil T)) xs))
    (by (induction xs (y ys ih) (reduce weak) ?step))))
```

`lake exe geb-author check Draft.proofs.geb` writes one diagnostic, whose
line is broken here and its goal abridged, and exits with status 1:

```
Draft.proofs.geb:3:47: error: the script of the theorem append-nil leaves the hole ?step
open, at the goal (internal () (forall ((y T) (ys (List T))) (implies (ih …) (equal … …))))
  (internal ()
    (forall ((y T) (ys (List T)))
      (implies (ih (equal (Lists.append ys (nil T)) ys))
        (equal (Lists.append (cons T y ys) (nil T)) (cons T y ys)))))
```

The diagnostic's line holds the goal, so that an editor reading
diagnostics a line at a time keeps it; a goal of more than 72 characters
is also laid out on the lines after it. The problem matcher of the `geb`
extension and the format of `editors/efm-langserver/config.yaml` read the
line as they read every diagnostic.

The goal is a statement of the internal language
({ref "internal-statements"}[Statements over the internal language]),
whichever language the theorem is stated in: the object variables, the
variables of the context with their types, the hypotheses, and the equation
to prove. Its names are those the script has at the hole, here the `y`,
`ys` and `ih` that the induction's script gives. A variable or a hypothesis
that a tactic adds without a name, as the case analysis of bits and the
searches by rounds add them, and a variable that a term binds, is named by
an underscore before its position: `_3`, the variables counted from the
outermost, or `_h0`, the hypotheses from the first. The sides and the
hypotheses are reported reduced by β and by the components of pairs
wherever those apply, under binders too. A tactic that splits a variable,
generalizes a term or takes an induction states the goal of the script
within it by applying abstractions to the new variables, and the reduction
leaves the terms the script is written about. A type or a term that the
syntax of statements does not write is reported as `(opaque LABEL PART…)`,
which no document reads. A goal without one is a statement that a document
reads, so that a goal may be stated as a lemma as it is reported.

A script that does not prove its theorem is reported in the same form, at
each innermost step that fails, with the goal that step is given. With the
script `(induction xs (y ys ih) (normalize 0) …)` in the document above:

```
Draft.proofs.geb:3:33: error: the script of the theorem append-nil does not prove it: this
step exhausted its reduction budget, at the goal
(internal () (equal (Lists.append (nil T) (nil T)) (nil T)))
```

For `normalize` and `reduce`, the report distinguishes a reached fuel
boundary from a reduction that finishes at the requested depth with
unequal results. A diagnostic pass uses the evaluator's same rounds and
rules with a failing zero-fuel continuation. It reports exhaustion only
when ordinary evaluation returns a partial result and that pass fails.
Neither outcome refutes the goal. Other search steps retain their ordinary
failure report; this distinction does not measure their case-split budgets.

The runner runs a script once as it is written. Where the script proves
nothing, the runner runs it again, each script within it then returning its
goal where it proves nothing, so that the steps reported are those that
fail with every script within them proving its goal or itself reported. An
alternative, `(first SCRIPT SCRIPT)`, is reported by the failure of its
second script, its first being run as it is written. A script that a
tactic reads at several cases, as `bits-cases` reads its scripts, is
reported once for each case at which its hole is reached or its step fails.
A hole that no proof reaches, as the second script of an alternative whose
first proves the goal, states no obligation, and its theorem is proved.

A theorem with an obligation is not proved, and the theorems after it are
proved under it: it and its companion are entries of the development
without derivations, so that a rule naming it rewrites by it. One run
therefore reports every theorem of a development that has an obligation,
and a theorem may be proved from a lemma whose proof is still a hole. The
development has no certificate until no obligation remains.

The report is the prover's and no checker certifies it. The tactic of a
hole returns, as the derivation of its goal, a leaf of no rule of the
checker that keeps the goal; the tactics build their derivations around
those of the scripts within them and read none of them, so the leaf reaches
the runner within the derivation of the theorem's script, and the runner
reports the leaves it finds there and gives that derivation to no checker.
The checker of developments rejects a derivation that holds one. The
checker of holes of the Bootstrap chapter
({ref "typed-holes"}[Typed holes]), which certifies a theorem under the
obligations of its holes, is a separate checker, written in Lean. The
hole's form, the leaf, the goal's statement and the report are in
`bootstrap/authoring.geb`, and the host finds an obligation's place in the
document as written, after the abbreviations are expanded, in
`GebHost/Authoring.lean`.

# Definitions and natural numbers
%%%
tag := "definition-scripts"
%%%

Version `4` reads what version `3` reads, and adds the natural numbers, the
definitions that a development declares, and every connective among the
constants of a development:

```
DOCUMENT ::= (proofs 4 HEADER… FORM…)
FORM ::= … | (definition NAME ((x TYPE) …) TYPE ITERM)
TYPE ::= … | Nat
ITERM ::= … | zero | (succ ITERM) | (nat-rec ITERM (r) ITERM ITERM)
        | NAME | (NAME ITERM…)
RULE ::= … | (unfold NAME)
SCRIPT ::= … | (nat-induction x FUEL RULE…)
```

`Nat` is the natural numbers object, `zero` and `(succ t)` its zero and
successor, and `(nat-rec z (r) s n)` the fold of the number `n`: `z` at
zero, and at a successor the term `s`, in which `r` is the fold's value at
the number before it. The zero and the successor are primitive arrows of a
development of version `4`, after those of the lists, the trees and the
coproducts, and its reductions compute the fold at each. No variable of a
document of version `4` takes the name `zero`, `succ` or `nat-rec`.

A form `(definition NAME ((x TYPE) …) TYPE ITERM)` declares a definition of
the internal language, in no object variables: `NAME` at parameters of the
types given is the term, of the type given, which is read in the parameters.
The name is one a variable may take, so none the kernel's reader reserves,
and is that of no definition of the program, of no theorem and of no
definition declared before it. The definitions of a development follow the
connectives' among the constants it is checked with, in the order of their
forms, each read and checked with those before it, and their declarations
follow the connectives' rules in its certificate, before the theorems',
under their names. In the forms after a definition's, of its document and
of the documents after it in the development, `(NAME t…)` applies it to a
term for each of its parameters, and `NAME` alone is a definition without
parameters. The name then stands for the definition wherever it is written
in those forms, as an abbreviation's does for its items, and `Nat` for the
natural numbers, so that no variable, hypothesis or theorem of those forms
takes either name. The reductions keep a declared definition folded, as they
keep the connectives: a rule `(unfold NAME)` unfolds it, and a rule
`(folded NAME…)` may name it among the definitions it keeps.

`nat-induction` proves the goal by induction on its innermost variable `x`,
a natural number: at zero, and at a successor under the induction
hypothesis, each by normalization within the budget with the rules, the
hypothesis rewriting at the successor. It is
`Geb.FreeTopos.Internal.byNatIndHyp`.

The connectives of a development of version `4` are those of
`Geb.FreeTopos.Internal.Logic`: truth, conjunction and implication and,
after them, the universal quantification, falsity, negation, disjunction and
the existential and unique existential quantifications, with the
introduction and elimination rules of each, which begin the certificate
(`bootstrap/free-topos/logic.geb`). A test compares the definitions and the
rules with Lean's
(`GebTests/Prototypes/FreeTopos/InternalLogicMirror.lean`). Version `4`
reads no term and no tactic of the connectives after implication; its
certificates have their layout, so that the forms that will read them add no
declaration to a certificate.

The cache of a development of version `4` keeps the declarations of its
definitions among its globals. An added definition leaves theorems
whose dependencies are unchanged taken from the cache; a changed dependency
requires their derivations to be checked
({ref "proof-cache"}[The cache of a development]). A document of version `4`
imports documents of versions `1` to `4`.

The development of the fundamental lemma of the evaluator, about the program
of `bootstrap/normalization.manifest`, declares its definitions in this
form, the addition of natural numbers, by which the levels of the
evaluator's fuel are counted, the first of them, and proves the lemmas of
addition by `nat-induction`: zero and a successor on each side,
associativity and commutativity. Its statements after those are formulas of
the connectives, and it is stated and proved in version `6`
({ref "reduction-scripts"}[Reductions and cited theorems in formula proofs]).

# Formula statements and proofs
%%%
tag := "formula-scripts"
%%%

Version `5` accepts any internal term of type `Omega` as a conclusion or a
named hypothesis. It reads all the connectives already defined and checked
in version `4`:

```
DOCUMENT ::= (proofs 5 HEADER… FORM…)
PROPOSITION ::= FORMULA | (assuming (h FORMULA) … FORMULA)
FORMULA ::= ITERM                         ; checked at Omega
ITERM ::= … | false | (and ITERM ITERM) | (or ITERM ITERM) | (not ITERM)
        | (all TYPE ITERM) | (exists TYPE ITERM) | (exists-unique TYPE ITERM)
SCRIPT ::= … | (truth) | (hypothesis h) | (assume h SCRIPT)
         | (and-intro SCRIPT SCRIPT) | (and-elim h (hp hq) SCRIPT)
         | (imp-elim h SCRIPT name SCRIPT)
         | (or-left SCRIPT) | (or-right SCRIPT) | (or-elim h (hp hq) SCRIPT SCRIPT)
         | (all-intro x SCRIPT) | (all-elim h ITERM name SCRIPT)
         | (exists-intro ITERM SCRIPT) | (exists-elim h (x hx) SCRIPT)
         | (false-elim SCRIPT) | (unfold-formula SCRIPT)
         | (unfold-hypothesis h name SCRIPT)
         | (use THEOREM (TYPE …) (ITERM …) SCRIPT …)
```

These propositions occur inside `(internal (X …) PROPOSITION)`, optionally
under the existing outer `(forall ((x TYPE) …) PROPOSITION)` context binder.
The logical term `(implies P Q)` retains its binary meaning, including when
`P` is a predicate application such as `(P x)`. Named assumptions use
`assuming` so that those two forms are unambiguous. To move a version `4`
internal statement to version `5`, change its outer named-hypothesis form
from `implies` to `assuming`; logical implications stay as they are. The new
connective keywords and `assuming` are reserved in version `5`, so bindings
that used those names need renaming.
Kernel statements keep their existing equational grammar. Imported documents
retain their own version, and versions `0` through `4` retain their meanings
and certificate formats.

A quantifier takes a predicate of type `(Arrow TYPE Omega)`, either a
lambda such as `(lam ((x X)) (P x))` or a term such as `P`. `all-intro`
introduces a fresh variable; `all-elim` instantiates its named hypothesis
at a term and names the resulting hypothesis. `exists-intro` supplies a
witness; `exists-elim` introduces a fresh witness and its hypothesis only
within its child script. Instances of lambda predicates are beta-reduced
before the child script sees them. The checker validates the witness type
and the quantified proof's context.

`assume` proves an implication under its antecedent. `and-intro` proves its
two conjuncts; `and-elim` gives its child both conjuncts of a named
hypothesis. `imp-elim` proves the antecedent of its named implication with
its first script, then gives its second script the named consequent.
`or-left` and `or-right` choose a disjunct; `or-elim` proves the same
conclusion under each disjunct, with `hp` visible only in its first branch
and `hq` only in its second. `false-elim` proves the goal from its child's
proof of falsity. `hypothesis` requires the goal to match its named
hypothesis. Every introduced name is fresh in its scope.

`unfold-formula` unfolds the goal's outer definition once, and
`unfold-hypothesis` names the result of unfolding a hypothesis once. These
expose negation as implication to falsity, and unique existence as existence
conjoined with uniqueness, so their proofs use the same scripts.
They also unfold definitions declared by the document.
`use` applies an earlier theorem, including an imported one, at explicit
object and variable arguments in the order of its written binders. Its child
scripts prove the instantiated hypotheses in their written order; the
instantiated conclusion must match the goal.

Equation scripts still prove equations directly. At a general formula `P`,
they instead prove `(equal P true)` and convert that proof back to `P`.
Logical scripts can also prove a goal explicitly equating a formula with
truth. Formula declarations retain their original conclusions in the saved
certificate; their rewriting companions equate those conclusions with truth,
in the requested normal form. The adapters and logical scripts are written
in `bootstrap/formula.geb` and `bootstrap/authoring.geb`, and every resulting
derivation passes the existing checker. No rule is added to it.

The development in `examples/authoring/Logic.proofs.geb` uses these scopes
to transport an existential witness along a function. It also imports the
version `1` pair development.
Its canonical document and certificate are recorded beside that development's
artifacts, regenerated and replayed by `scripts/authoring.sh`.

```
lake exe geb-author prove examples/authoring/Logic.proofs.geb /tmp/logic.cert
lake exe geb-author replay examples/authoring/Logic.proofs.geb /tmp/logic.cert
```

`scripts/tests/test-proof-formulas.sh` exercises formula type checking, the
logical scripts, rejection of escaping or mistyped witnesses and branch
hypotheses, goal display, cache reuse, conversion between durable spellings
and replay against changed statements.

# Reductions and cited theorems in formula proofs
%%%
tag := "reduction-scripts"
%%%

Version `6` reads what version `5` reads, and adds the scripts by which a
proof of a formula reduces a hypothesis, compares its goal with one, and
cites an earlier theorem as a hypothesis:

```
DOCUMENT ::= (proofs 6 HEADER… FORM…)
SCRIPT ::= … | (reduce-hypothesis h g DEPTH (RULE…) SCRIPT)
         | (matches h DEPTH RULE…) | (absurd h DEPTH RULE…)
         | (obtain h THEOREM (TYPE…) (ITERM…) SCRIPT… SCRIPT)
         | (formula SCRIPT)
```

* `reduce-hypothesis` proves the goal under a hypothesis `g` cut in: the
  hypothesis `h`, a formula or an equation, reduced to the depth with the
  rules, which precede those of the script around it.
* `matches` proves a goal that has, at the depth and with the rules, the
  normal form of the hypothesis `h`.
* `absurd` proves any goal from the hypothesis `h` whose normal form, at the
  depth and with the rules, is falsity.
* `obtain` proves the goal under a hypothesis `h` cut in: the conclusion of
  the earlier theorem at the objects and at the terms for its variables, in
  the order of its written binders. The scripts before the last prove the
  theorem's hypotheses at those objects and terms, in their written order,
  and the last proves the goal.
* `formula` proves the goal by its script, the goal read as a formula: an
  equation by the script's proof of the equation of its sides, and any
  other formula by the script's proof of its equality with truth. Under
  `(reduced DEPTH …)`, whose script is given the goal's normal form, it lets
  a script of equations prove a normal form that is an equation.

In version `6`, `(holds h (g) SCRIPT)` also takes a hypothesis `h` that
equates a formula with `true`, and cuts the formula in. The hypothesis of an
induction on a formula, which `induction`, `tree-induction` and the other
tactics of equations state as the formula's equality with truth, is so
brought to the formula. A rule that names a hypothesis rewrites by it as it
stands, so a script reduces an equation among its hypotheses before a rule
names it, by `reduce-hypotheses` an equation and by `reduce-hypothesis` any
formula. A document of version `6` imports documents of versions `1` to
`6`.

The scripts compose the derivations of the Lean developments' deducers, in
`bootstrap/formula.geb` (`Formula.reduceHypothesis`,
`Formula.matchHypothesis`, `Formula.refuteHypothesis` and
`Formula.obtainTheorem`), and add no rule to the checker. The case analysis
of a term, which those deducers take from a lemma, is `obtain` at the lemma
followed by the eliminations of its conclusion: for a term `x` of the
bitstrings and the lemma `list-cases`, that a list is empty or a
construction,

```
(obtain c list-cases (Bit) (x)
  (or-elim c (e0 e1) EMPTY
    (exists-elim e1 (b e2)
      (exists-elim e2 (bs e3) (reduce-hypotheses full (e3) CONSTRUCTION)))))
```

where `EMPTY` is proved under the equation `e0` of `x` with the empty list,
and `CONSTRUCTION` under the equation `e3` of `x` with the bit `b` before
`bs`, reduced so that a rule naming it rewrites the normal form of `x`. A
test that a conditional is stuck on is decided so, by the case analysis of
its value, and the case in which it fails is refuted by `absurd` at the
hypothesis that the test's truth follows from.

The documents `normalization-base.proofs.geb`,
`normalization-const.proofs.geb`, `normalization-rel.proofs.geb` and
`normalization.proofs.geb` under `bootstrap/proofs/`, each importing the one
before it and the first `weakening-lemmas.proofs.geb`, state and prove in
this version the developments of
`GebTests/Prototypes/FreeTopos/NormalizationBase.lean`,
`NormalizationConst.lean`, `NormalizationRel.lean` and `Normalization.lean`:
the fundamental lemma of the evaluator written in Geb, that a term with some
type evaluates, in an environment related to its context, to a value related
at that type, about the program of `bootstrap/normalization.manifest`.

The first declares the statement's definitions: the addition and the fuel of
a natural number, convergence, the relation at a type by the fold of the
type, the relations of an environment and of a program's definitions, the
evaluator's functions at a level, and the folds of the type checker and of
the evaluator. Neither source names its fold, and each is a definition
whose term writes the fold out, the checker's as its source does and the
evaluator's as the rose tree's fold that the kernel's fold translates to. A
theorem equates the source's function with the definition's component, and
the lemmas on a fold are stated of the definition. Where the Lean
developments compute an equation of their vocabulary by reduction, the
document states it as its source writes it, the checker's case and the
evaluator's step at each label among them, and its companion is its normal
form with the vocabulary kept folded. Where they search for the data that a
hypothesis's reduction waits on, splitting bits to a depth, the document
decides each test of the checker's case by the case analysis of its value
and inverts the type it tests by a lemma.

# Statements over the datatype language
%%%
tag := "typed-statements"
%%%

Version `7` reads what version `6` reads, and adds statements whose types and
terms are those of the datatype language:

```
DOCUMENT ::= (proofs 7 HEADER… FORM…)
STATEMENT ::= … | (typed TYPED)
TYPED ::= (forall (BINDER…) EQUATIONS) | EQUATIONS
BINDER ::= (x DTYPE) | (x DTYPE h)
EQUATIONS ::= (implies (h DEQUATION) … DEQUATION) | DEQUATION
DEQUATION ::= (equal DTERM DTERM)
```

A type `DTYPE` and a term `DTERM` are a type and a term of the datatype
language, as a source after the program's sources writes them outside every
module: the program's declarations under their qualified names, a
declaration with type parameters followed by a type for each, and the
forms of a datatype, its constructors, case analysis and structural
recursion, its representation `(rep e)`, its decoding `(decode D e f c)` and
its data `(datum D d)`. The compiler types them, so the two sides of an
equation have one type of the datatype language, a datatype and the trees
being distinct types in a statement as they are in a program, and a
statement it rejects is reported at the theorem's name.

A statement `(typed Q)` is the statement over the kernel of its erasure.
The typing gives each term a kernel term, in which a value of a datatype is
its tree, and the statement's variables have the kernel types of their
types' erasures, its hypotheses and its conclusion being the equations of
the erased terms. A datatype is the trees its recognizer accepts, and a
variable of a datatype's type ranges over every tree unless its binder
states otherwise: a binder `(x D h)`, `D` a datatype, adds the hypothesis
`h`, before the statement's own, that `x` is a member of `D`,

```
(equal (decode D (rep x) (lam ((x D)) 1) 0) 1)
```

the decoding of the tree of `x` at `D` being the first of its branches
exactly where the recognizer of `D` accepts the tree. A statement proved
without that hypothesis holds of the erased program at every tree, which is
more than its types say; a statement that holds of the members alone, as
that a value is rebuilt from its case analysis, takes the hypothesis.
Membership in a type that is no datatype, a type of lists of a datatype
among them, is written as a hypothesis of the statement, the equation of a
test with its value at the members.

The terms of a theorem's statement are compiled, not read by the proof
runner. They are one definition after the program's sources, named by the
theorem's name after `__geb_statement_`: the abstraction over the
statement's binders of its equations paired, the hypotheses' before the
conclusion's, each the conditional `(if 1 L R)` between its sides, which the
typing accepts where the two have one type and whose erasure keeps both.
The runner gives these definitions for the theorems of a development
(`Authoring.typed`), the host compiles them after the program, and the
runner reads each statement from the kernel type and the translation of its
definition (`Authoring.readTyped`). The program a development with such
statements is proved against is therefore the manifest's followed by those
definitions, and its certificate, and its cache, are of that program. The
compiler writes with the definitions what they alone refer to: the instance
of a declaration with type parameters at the types a statement uses it at,
and the recognizer of a datatype a statement decodes. A theorem of a
library about such a declaration is so proved in a client's program whether
or not the client uses the declaration at those types.

The script of such a theorem is read as that of a statement over the
kernel, and its goals are statements over the internal language. A term the
script writes is a term of the internal language, in which a definition the
compiler names by its use is the quoted atom of that name, the constructor
of the optional values of trees being `"(Optional.some T)"`. The goal of a
hole is the statement of the erasure, which a document reads back in a
program that has the definitions it names. A document of version `7`
imports documents of versions `1` to `7`.

The documents of `library/` state the library's theorems over its
datatypes. `Trees.proofs.geb` holds lemmas of every program by which a proof
takes a tree apart: a tree is the node of its unfolding, with the two
lemmas on the folds of lists that prove it, a tree is the node of a label
and children, a list is empty or a construction, and a bit is one of the
two. `Datatypes.proofs.geb` imports it and states, of the optional values,
that the value of one that holds a value is that value and the value of the
one that holds none is the default, at a declaration with type parameters
that the library uses at the trees nowhere; and, of the byte strings, that a
byte string is the byte string of its bytes:

```
(theorem bytes-of-bytes
  (typed
    (forall ((b Bytes.Bytes member))
      (equal (case b ((Bytes.bytes & cs) (Bytes.bytes cs))) b)))
  (by …))
```

The statement holds of the members of `Bytes.Bytes`, the trees of label 0,
and of no other tree, whose label the right side keeps. Its script takes
the tree apart by the lemmas, as the scripts of version `6` decide a test by
the case analysis of its value
({ref "reduction-scripts"}[Reductions and cited theorems in formula proofs]):
the tree is the node of a label and children, and the label is empty or a
bit before a bitstring. At the empty label both sides reduce to the node of
label 0 over the children. At any other the hypothesis `member` reduces to
the equation of the leaves 0 and 1, from which `congruence` cuts in the
equation of falsity with truth, the values at their labels of a conditional
between truth and falsity, and `absurd` proves the goal.

```
lake exe geb-author prove library/Datatypes.proofs.geb /tmp/datatypes.cert
lake exe geb-author replay library/Datatypes.proofs.geb /tmp/datatypes.cert
```

A recognizer compares the arity of a node with the number of a
constructor's fields, a test of the length of the list of the children that
reduction decides at a list of a known length alone. The case analysis of a
member of a datatype whose constructors have fixed numbers of fields, as
that an optional value is none or holds a value, is the tactic of version
`8` ({ref "member-cases"}[The case analysis of a member of a datatype]).

`scripts/tests/test-proof-typed.sh` proves and replays the library's
documents, alone and against a program that names the library as a layer,
and exercises hypotheses, statements without variables, declarations at
types the program uses them at nowhere, the statements the compiler and the
reader reject, goals, the cache, the durable spellings, a record of the
development (`scripts/preserve.py`), the transport of a certificate to a
changed program and navigation.

# Theorems about a module
%%%
tag := "module-theorems"
%%%

A document of version `13` states theorems about a module with parameters by a form
`(module PATH THEOREM…)`, `PATH` the module's path from the root, as an import names it, and
each theorem stated over the datatype language in the module's scope: its parameters, the
names its named telescopes bind and its own definitions. Such a theorem is proved at each
instance of the module the program writes, and a module's certificates are checked at each
instance there.

The host gives the runner the instances of the modules with parameters that the program
writes, each with its name in the flat program, the module's path and its certificates
(`Geb.Kernel.instancesOf`), and compiles the definitions of the statements of the form's
theorems, and of the module's certificates, at the end of the module
(`GebHost.Authoring.appendInModule`). The module's elaboration at opaque arguments then types
each statement over the parameters, and each instance holds its own definition of it, under the
instance's name. In its place the form stands for, at each instance in the order the program
writes them, a theorem for each certificate `(parameter (h P))`, under the instance's name
qualified by `h`, of `P` at the instance, proved by `(instance NAME (x…) () full)` with `NAME`
the theorem the import names and `x…` the variables of `P`, so that the theorem at those
variables and `P` at the instance have the same normal forms; then each theorem of the form,
under the instance's qualified name, of its
statement at the instance, its script with each name of a certificate or theorem of the form,
or of a definition of the instance, qualified by the instance's name
(`Authoring.moduleTheorems`). A statement at an instance is written `(typed Q NAME)`, read
from the definition `NAME`; the expansion writes it, and a document that writes it is rejected.
The library's `library/Monoids.proofs.geb` states of `Monoids.Fold` that the unit before a list
leaves its product unchanged, citing the certificate `left-unit`:

```
(module Monoids.Fold
  (theorem product-unit-cons
    (typed (forall ((xs (List m.A))) (equal (product (cons m.e xs)) (product xs))))
    (by (instance left-unit ((product xs)) () full))))
```

At the import `Monoids/Appending` the form stands for the theorem `Monoids/Appending.left-unit`,
proved by `(instance append-nil-left (x) () full)`, and the theorem
`Monoids/Appending.product-unit-cons`, its script citing that theorem and the instance's
definition `Monoids/Appending.product`.

A theorem about a module is thus proved once for each instance. A locale's theorems are
instead proved once over its parameters and instantiated at each interpretation
{citep Ballarin2014}[]; that form follows the bootstrap.

# The case analysis of a member of a datatype
%%%
tag := "member-cases"
%%%

Version `8` reads what version `7` reads, imports documents of versions
`1` to `8`, and adds one script:

```
SCRIPT ::= … | (member-cases h x LEMMA CASE…)
CASE ::= (FIELD…) SCRIPT | (FIELD… & REST) SCRIPT
```

The script proves an equation under the hypothesis `h` that the variable
`x`, a tree, is a member of a datatype: the hypothesis that a binder
`(x D h)` of a statement over the datatype language names
({ref "typed-statements"}[Statements over the datatype language]). It has
one case for each constructor of the datatype, in the order of their
declaration, a constructor's label being its position: the names of the
constructor's fields, the last after `&` where the constructor's last field
takes the remaining children, and the script that proves the goal at that
constructor. `LEMMA` names the theorem that a tree is the node of its
unfolding, `lambek` of `library/Trees.proofs.geb`.

A case's script is read in the variables of the constructor's fields, each a
tree, with the variables and the hypotheses of the goal. Its goal is the
script's at the tree of the constructor's label over the fields, written as
the node of the label's bitstring and the list of the fields, which a
reduction computes on. The name `h` there names the normal form of the
hypothesis at that tree, the hypothesis itself being no longer named: the
equation of the tree of label 1 with itself where every field is a tree,
and otherwise what the recognizer's tests of the fields that are members of
datatypes reduce to.

From version `12`, a script can select additional hypotheses by name.

```
SCRIPT ::= … | (member-cases (h h₁ …) x LEMMA CASE…)
```

The first name is the membership hypothesis. Each further name selects a
distinct hypothesis. The script reverts these hypotheses before splitting
`x`. In each constructor's case it introduces them in the listed order.
Each name then refers to its hypothesis with the constructor's tree
substituted for `x`. Unlisted hypotheses keep their original bindings.
The single-name form specializes only the membership hypothesis.

The tactic is `Geb.FreeTopos.Tactics.byMemberCases`
(`Geb/Prototypes/FreeTopos/Tactics/Members.lean`), written in Geb as
`Tactics.byMemberCases` of `bootstrap/free-topos/tactics.geb` and proved
in Lean to construct the same derivations
(`GebTests/Prototypes/FreeTopos/Agreement/Tactics.lean`). It reverts the
hypothesis, proving the implication of the goal by the hypothesis equal to
truth, so that a case analysis of the tree reaches the hypothesis as it
reaches the goal. It then takes the tree apart, into a label and a list of
children by the lemma, the label into its bits, as many as distinguish the
labels of the constructors, and the list of children into as many elements
as the constructor of the label has fields. At each case it introduces the
hypothesis again and reduces it. At a label of no constructor, and at fewer
children than a constructor's fields, the hypothesis reduces to the
equation of the trees of labels 0 and 1, from which the tactic proves the
goal: the conditional on a tree's label between the goal's two sides is the
one side at the first tree and the other at the second.

At more children than a constructor of a fixed number of fields has, the
list of children is a number of elements before a list that is a variable,
and the recognizer's comparison of the list's length with the number of
fields does not reduce: the length is that number of successors of the
length of the variable, a fold that is stuck. The tactic reduces the
hypothesis with the successor of the translation's library kept folded,
finds the term its successors are applied to, generalizes that term to a
variable, a bitstring, and takes the cases of the variable's lowest bits,
one more than the bits of the number of fields. At each of them the
comparison reduces, to falsity, and the hypothesis is refuted as at a label
of no constructor. The arithmetic of a node's arity is so decided by
cases and by reduction, and no lemma on it is cited.

A constructor whose last field takes the remaining children has no such
case: its recognizer tests that the children are at least its other fields,
and the script of its case is read at those fields before a list, the
variable `REST`. The hypothesis there keeps that test, which does not
reduce at a list that is a variable, and the tests of the remaining
children.

`library/Members.proofs.geb` states theorems of the library's datatypes so
proved: an optional value is rebuilt from its case analysis,

```
(theorem option-of-cases
  (typed
    (forall ((m (Optional.Option T) member))
      (equal
        (case m ((Optional.none T) (Optional.none T))
          ((Optional.some T x) (Optional.some T x)))
        m)))
  (by (member-cases member m lambek () (reduce full) (x) (reduce full lambek))))
```

as are a failure of a request, of three constructors, and a request, whose
constructors have one field and two; and a byte string is the byte string
of its bytes, by the one case `(& cs)` of the constructor of `Bytes.Bytes`.
A case of fields cites `lambek`: the case analysis the statement writes
takes a field as a child of the tree, which the translation rebuilds from
its unfolding.

`library/Optional.proofs.geb` proves `option-of-or-else` with
`(member-cases (member value) m lambek …)`. Its hypothesis `value` says
that `Optional.orElse T d m` equals `y`. In the `some x` case, reducing
the specialized hypothesis with `lambek` gives `x = y`, which proves
that rebuilding the option with `y` preserves it. In the `none` case
the goal holds by reduction alone.

```
lake exe geb-author prove library/Members.proofs.geb /tmp/members.cert
lake exe geb-author replay library/Members.proofs.geb /tmp/members.cert
```

`scripts/tests/test-proof-members.sh` proves and replays the document, alone
and from a program that names the library as a layer, and exercises a
constructor of a field before the remaining children, the cases a
datatype's constructors do not have, a hypothesis that is not one of
membership, the names a case may not take, goals at a hole of a case, and
the versions before `8`, which do not read the script.

# The soundness of the datatype language at an atom
%%%
tag := "datatype-atom"
%%%

The document `bootstrap/proofs/datatype-atom.proofs.geb` states and proves
the first deduction of the datatype language's soundness, the development
of `GebTests/Prototypes/FreeTopos/DatatypeBase.lean`: the soundness of the
stage-1 compiler's typing at an atom, about the program of
`bootstrap/datatype-soundness.manifest`. It imports
`normalization-rel.proofs.geb`, so that the lemmas of the evaluator's
fundamental lemma are proved again of that program, as a document that
imports a development proves it in a larger program
({ref "internal-statements"}[Statements over the internal language]).

The document declares the statement's definitions
({ref "definition-scripts"}[Definitions and natural numbers]). The relation
at a type of the datatype language, `typed-related`, is the fold of the type
into predicates on values in a context, the program's definitions with the
markers of its datatypes: it is the fundamental lemma's relation at the
kernel's types, and at a datatype it holds of the quotations of the
datatype's members. With it are the relations of an environment to a named
context and of the definitions to the typing environment's, the coherences
of the reader's numeral abbreviations, names and keywords with the typing
environment, and the recognizers' agreement with membership. The soundness
at a source form, `typing-sound-at`, states under those hypotheses that if
the form expands, its expansion has a type, and the expansion's erasure, its
numeral abbreviations expanded, resolves in the scope of a named context's
names, then the resolved term's evaluation converges to a value related at
the type.

The lemmas are those the Lean development proves before the case of an
atom:

* The equality of trees is reflexive, by induction on the tree.
* The reader's index of a name among names and the typing's type of a name
  among named types are stated at the empty list and at a construction, and
  the first field that the erasure of a clause reads by the case analysis of
  a node's children is the node's first child.
* Each function of the pipeline is stated at an atom. The expansion, the
  erasure and the typing are structural recursions, which the compiler
  writes as the kernel's fold whose step sees the node, so that the
  children their step is given are the atom's characters by the lemma of
  `normalization-const.proofs.geb` on that fold, at the type of each fold's
  values. The reader's resolution and the test of source forms rebuild a
  node from their children's results in their own steps: a definition names
  each of the two folds, written as its source writes it, and the first
  component of the fold at a tree is the tree by the uniqueness of the
  tree's fold, as the first component of the type checker's fold is. The
  expansion of numeral abbreviations at an atom is the abbreviation of the
  atom's name where it has one, and the test of source forms gives that the
  expansion fixes the atom's characters.
* The reader's scope of a named context's names agrees with the context at
  a name that is neither a numeral nor abbreviated: a name with a type in
  the context has an index in the scope, and a name with an index in the
  scope has the type of the context's entry at that index. Both are by
  induction on the context.
* Each primitive's constant is related at the primitive's type in the
  typing, by the fundamental lemma's relation of it at the kernel's type,
  the two relations unfolded at the type to one formula; a quotation is
  related at the type of trees and the unit value at the unit type.
* A name with an index among the primitives' names has the index of one of
  them: the name's equality with each primitive's name is decided in
  order.

The soundness at an atom decides the typing's tests in the typing's order,
each with the reader's test at the same name, by the case analysis of the
test's value ({ref "reduction-scripts"}[Reductions and cited theorems in
formula proofs]). A keyword and a name the erasure binds have no type. A
numeral, and a name that abbreviates one, resolve to a quotation. A name
with an index in the scope is a variable, whose value the environment's
relation gives at the entry the scope's agreement finds. A name with a type
among the definitions is a reference, whose evaluation converges by the
definitions' relation. A primitive's name is the primitive of its index
among the primitives' names; the unit value's is the unit value; and any
other name has no type.

Five properties of the proof runner constrain the document:

* A theorem's companion is, unless the theorem states another, its sides in
  weak normal form with every definition unfolded
  ({ref "development-scripts"}[Abbreviations, folds and searches]). Where a
  side applies a function of the pipeline to a variable, that reduction
  unfolds the function's cases and the functions they call: the check of a
  document with one such theorem, its script a hole, was stopped at 15
  gigabytes of memory. Every theorem of the document therefore states its
  companion's normal form, `(normal full RULE…)`, under a rule
  `(folded NAME…)` that keeps the pipeline's functions folded, and its
  scripts reduce under such a rule.
* The rules of a `with-rules` are prepared where the script gives them. In
  one run, a script of the soundness at an atom with five nested
  `with-rules` of the document's vocabulary had not ended in 500 seconds,
  where the script without them ended in 186. The case analysis therefore
  gives its rules once, around the whole script: the equation of each case
  is reduced by the equations before it (`reduce-hypothesis`), and the
  reductions after it name the reduced equation as a rule.
* A normal form writes a term bound by `let` at each of its occurrences.
  The reader's index of a name in a construction reads the name's index
  in the rest twice, so its normal form at the list of the primitives'
  names, the tests of the name's equality undecided, doubles at each name.
  The document states the index at a construction through a definition of
  its own, `index-after`, of the equality's bitstring and the rest's
  index, which the reductions keep folded, with its equations at an
  equality that fails and at one that holds.
* A step of a script takes longer as its goal has more hypotheses. With
  the name's equality with each primitive's name decided inside the
  soundness at an atom, the branch of a name that is no primitive's took
  1514 seconds in one run; with those tests in a lemma of one hypothesis,
  whose conclusion's cases the theorem takes, the branch took 199.
* A term `(kernel t)` does not read a variable that a fold of lists binds.
  The name and the type of a named context's entry, the entry's first and
  second children, are therefore applications of two closed kernel
  functions.

```
lake exe geb-author prove bootstrap/proofs/datatype-atom.proofs.geb \
  /tmp/datatype-atom.cert
lake exe geb-author replay bootstrap/proofs/datatype-atom.proofs.geb \
  /tmp/datatype-atom.cert
```

`scripts/proofs.sh` proves and replays the document with the other
developments of `bootstrap/proofs/`. In one run on one machine with no
cache, the development was proved in 101 minutes and its certificate, of
14 megabytes, replayed in 18; in runs with a cache, the imported lemmas
were proved against the program in 48 minutes, the document's lemmas in
about 6 and the soundness at an atom in 43. Its successor,
`bootstrap/proofs/datatype-list.proofs.geb`, proves the eight keyword
cases of `GebTests/Prototypes/FreeTopos/DatatypeList.lean` using the same
`typing-sound-at`. Quotation and the empty list read their operands as a
datum and a type. Pairing, the projections, the conditional and list
construction assume soundness at their operands. A binding assumes
soundness at the bound expression and the body and instantiates the latter
in the extended context. The proof runner proves and replays the list
document together with its imports ({ref "the-next-phase"}[The phase of the client]).
On one machine, proving the list development took 328 minutes from scratch
and 242 minutes with the imported theorems cached. Both runs checked and
wrote the same 18.7-megabyte certificate. A separate replay took 64 minutes.
`bootstrap/proofs/datatype-apply.proofs.geb` proves the soundness at an
application of `GebTests/Prototypes/FreeTopos/DatatypeApply.lean`. The
equations computing the stages of the program at an application, its
expansion, typing, erasure and resolution, are hypotheses of the theorem
`apply-sound`. With the imported theorems cached, proving the document took
70 minutes and wrote a 21.2-megabyte certificate, whose replay took 49
minutes.
`bootstrap/proofs/datatype-stages.proofs.geb` proves those equations, the
development `datatype-stages` of the same Lean module, and with them the
soundness at an application without them as hypotheses, the theorem
`application-sound`. A reduction that unfolds the function of a structural
recursion presents the rose tree's fold with its step written out, and
normalizes the step at each occurrence of the fold: in one run of a document
holding the lemmas alone, a script reducing the erasure's equation so had not
ended in 40 minutes, where the document's ended within one. The document
therefore declares a definition for the step of the expansion's fold and for
that of the erasure's, each the term the compiler writes, which a reduction
keeps folded as the Lean development's definitions of the folds are. A theorem
equates the stage's function with the fold by the definition, another its
value at a node with the step at the node and at the suspended folds at its
children, and another the step at a node with its body there. The typing's
and the reader's folds are the definitions `typing-result` and `resolve-fold`
of the documents before it, whose steps at a list are functions of the
program. The equations then follow by normalization under the hypotheses that
no keyword names the head, with no case analysis. The further elements being
a variable, the lists a step computes from the folds at them are equated with
the lists of the stage's results by induction on them. A lemma that a
reduction rewrites by has no variable of the unit type: a normal form writes
such a variable as the unit value, so that matching the lemma's left side
would not determine it. With the imported theorems cached, proving the
document took 101 minutes and wrote a 21.6-megabyte certificate, whose replay
took 74 minutes; both ran beside other checks on the same machine.
`bootstrap/proofs/datatype-lam.proofs.geb` proves the soundness at an
abstraction, the developments `datatype-app` and `datatype-lam` of
`GebTests/Prototypes/FreeTopos/DatatypeApp.lean` and
`GebTests/Prototypes/FreeTopos/DatatypeLam.lean`. The expansion writes an
abstraction over a list of binders as the abstractions over each binder in
turn, each over a list of one binder, so the document declares the soundness
at an expanded form, the definition `expanded-sound-at`: the statement of
`typing-sound-at` with the form in place of the expansion, without the
declarations of the expansion and the hypothesis of the expansion's presence,
both of which the Lean development's statement at expanded forms keeps. The
theorem `lam-one-sound` is the soundness at an abstraction over one binder, a
name at an annotation, given that at the body: it decides the typing's, the
reader's and the kernel's tests in their order, as the soundness at a binding
does. The erasure reads the binder, a list headed by the name, as it reads an
application, so the theorem takes from the typing's admission of the name as a
binder's that none of the erasure's keywords names it. `lam-binder-sound` is
the soundness at an abstraction over one binder that is any tree: it decides
the binder's label and children, a list of two elements being the case before
and the typing reading no binders from any other. `nest-sound` is the
induction on the list of binders, and `lambda-sound` the soundness at a source
form, from `typing-sound-at` at the body through its expansion. The typing's
function at a list has a case for each keyword, and a reduction that unfolds
it normalizes every case it does not decide. The abstraction's case reads the
forms of the nested lists of its binders and not their types, so the document
states the form of a list (`form-of-list`) apart from its type, which a rule
for the typing's result at a list would have a reduction normalize at each of
them. The typing tests the head's form against each keyword, so a reduction
decides the test only with the form of an atom among its rules: in one run of
a document holding the lemma alone, the equation of the typing at an
abstraction from which it reads no binders took 264 seconds without that rule
and was not proved, its goal printed in 159,084 lines, and 3 seconds with it.
An equation whose right side is a conditional on tests of terms kept folded
is proved by deciding each test, since normalization does not carry a function
into the branches of a conditional it is applied to. With the imported
theorems cached, proving the document took 77 minutes and wrote a
22.7-megabyte certificate, whose replay took 50 minutes.
`bootstrap/proofs/datatype-assembly.proofs.geb` proves the soundness at the
lists whose head no keyword names, the developments `datatype-expansion` and
`datatype-assembly` of
`GebTests/Prototypes/FreeTopos/DatatypeAssembly.lean`. The expansion of a
list, where it is present, is a list or the checked node of a case analysis
or of a structural recursion, the theorem `expansion-list-like`. The Lean
development proves it by deciding each test that the expansion's step at a
list is blocked on. The document decides none. It declares the label of an
optional form, read as a list's where the form is absent or a checked node
(`expansion-label`), and proves that this label of a conditional between two
optional forms is the conditional between their labels
(`expansion-label-cond`), as the label of a conditional between two trees is
(`label-of-cond`). A reduction that rewrites by those equations computes the
label at each branch of the step's conditionals, where it is a list's, and a
conditional between two terms of one value is that value (`cond-same`), so
that the label of the expansion of a list is a list's
(`list-expansion-label`). The erasure of a list and of each checked node is a
list by the same reduction. A lemma about a tree whose label is one of a
given few is stated without that hypothesis, as the equation of nested
conditionals on the tests of the label, whose branch at each test is the
lemma's left side and whose last branch and right side are its value
(`erase-label-cases`, `nums-label-cases`): `tree-cases` and `bits-cases`
prove it at every label, and under the hypothesis of a label the
conditionals reduce to the branch at its test. The erasure of a
list or checked node is so a list (`erased-list-like`), as is a list with its
numeral abbreviations expanded (`nums-list-label`), and no keyword names
either (`list-unnamed`, `list-like-unnamed`), a name being an atom's.
`applied-instance` instantiates the statement of the soundness at an
application, `applied-sound-at`, whose hypotheses are those of
`typing-sound-at` and that no keyword names the head as the typing, the
erasure and the reader read it. `list-application-sound` is the soundness at
a list headed by a list: the head's expansion is present where the list's is
(`expansion-head-present`), and is a list or checked node, which gives each
of those hypotheses. `atom-application-sound` is the soundness at a list
headed by an atom, given that no keyword of the typing or of the expansion
names the atom: the atom's expansion and erasure are the atom, its
characters are fixed by the expansion of numeral abbreviations, as the
list's test of source forms gives (`head-chars-fixed`), and the atom with
its numeral abbreviations expanded is the atom or, by the coherence of the
abbreviations, the atom of a numeral's characters (`atom-reading-unnamed`).
That no name of a numeral's characters is a keyword is stated once, at any
name whose characters are no numeral's (`numeral-unnamed`), where the Lean
development states it at each keyword of the reader; a use proves the
hypothesis at a keyword by evaluation. With the imported theorems cached,
proving the document took 81 minutes and wrote a 23.5-megabyte certificate,
whose replay took 54 minutes; both ran beside other builds and checks on the
same machine.
`bootstrap/proofs/datatype-data.proofs.geb` proves the soundness at the
representation of a datatype's member, the development `datatype-data` of
`GebTests/Prototypes/FreeTopos/DatatypeData.lean`. The typing gives the
representation of a term the type of trees where the term's type is a
datatype (`type-rep`), and the erasure writes it as the list of the term
alone (`erase-rep`), which the reader resolves as the term's application to
no arguments. The Lean development takes the soundness at that list from the
soundness at an application, and so proves that no keyword of the typing, of
the erasure or of the reader names the term as each reads it. The document
takes from the application the reader's equation alone (`resolve-app`): the
reader's application of an optional term to no arguments is the term, where
it is present (`apply-no-arguments`), so that the resolution of the list is
the term's (`resolve-single`) where no keyword of the reader names the term,
a formula the document declares (`reader-unnamed`). The formula holds of the
term's expansion, erased and with its numeral abbreviations expanded
(`read-expansion-unnamed`), by the label of the term. An atom is its own
expansion and erasure, and the typing gives no type to an atom that a keyword
names. The Lean development decides the atom's name against each keyword; the
document states the refutation once, at any name at whose atom the typing's
test of keywords holds (`keyword-atom-unnamed`): where the atom's name is
that name, by the soundness of the equality of trees the atom's characters
are the name's, at which the typing computes to no type, and a use proves
the test at a keyword by evaluation. The expansion of a list is a list or
checked node, whose erasure with its numeral abbreviations expanded is a
list, which no keyword names (`list-reader-unnamed`), and the expansion of a
tree of any other label is the stages' default form, to which the typing
gives no type (`expand-other-label`, `default-untyped`).
A value related at a datatype is related at the type of trees
(`data-related-tree`): where the typing's test of datatypes holds of a type,
its label is a datatype's (`data-type-label`, stated without the hypothesis,
as the equation of a conditional on the test), and the relation there holds
of the quotation of a member, a tree's quotation. `representation-sound` is
the soundness at a representation given that at its term. The equations of
the typing's forms of the checked nodes, which the Lean development states
for the typing's tests of keywords at the head of the application, have no
use in the document. With the imported theorems cached, proving the document
took 101 minutes and wrote a 24.3-megabyte certificate, whose replay took 59
minutes; both ran beside other builds and checks on the same machine.
`bootstrap/proofs/datatype-datum.proofs.geb` imports the representation
document and proves the soundness at a datum, the developments
`datatype-datum` and `datum-case` of
`GebTests/Prototypes/FreeTopos/DatatypeDatum.lean`. The typing reads the
form of the first operand as a type and gives that type where the form
names it as a datatype, the reader reads the form of the second operand as
a datum, the typing's test of a datum holds of that form and the datum read
is a member of the datatype (`type-datum`); the erasure writes the quotation
of the second operand's erasure (`erase-datum`). The reader therefore reads
the datum the typing read where the typing's form, the erasure and the
expansion of numeral abbreviations each fix the operand's expansion, which
two inductions on trees prove. Each is a `tree-induction` whose script
decides the node's label by `bits-cases` and introduces the formula's
hypotheses after the split, so that the script at a label reads them at
that label. The hypothesis the tactic gives at a node is the equation of the
list of the formula's truths at the children with a list of truths, which a
lemma converts to the formula at every child (`datum-fixed-collect`,
`typed-fixed-collect`); the Lean development generates that lemma from the
formula, and the two lemmas of the document share their script, an
abbreviation, as those of the folds document do. `typed-fixed` is that the
typing's form of a source form is the form. `datum-fixed` is that the
erasure and the expansion of numeral abbreviations fix a source form at
which the typing's test of a datum holds. At a list that test requires the
test at the head to be the numeral 2, which it is only at an atom whose
characters are a numeral's and whose name is none of the environment's
numeral abbreviations. `datum-two-shape` states without a hypothesis that
it is that numeral only at an atom, as the equation of the test of the
numeral with a conditional on the test of the tree's label, proved by
`tree-cases` and `bits-cases`.
No keyword of the erasure then names the head (`datum-head-unnamed`, by the
assembly document's `numeral-unnamed`), and the erasure of the list is the
list of its elements' erasures (`erase-datum-list`, by the stages
document's `erase-app`).
The relation at a datatype's type reads the type's name from the first
component of its fold's value at the type's first child, so the document
proves that the fold rebuilds the tree it reads (`related-first`). The
statement names the fold's step, which the atom document's definition of the
relation does not name apart from the relation, so the document repeats the
step as an abbreviation (`relation-step`); the proof is by the uniqueness of
the fold of trees (`tree-fold-uniqueness`), where the Lean development's is
by induction on trees. `datum-related` is that a member's quotation is
related at the datatype a form names. That the type has the label of a
datatype's and the form that of an atom is stated without a hypothesis, as
equations of conditionals on the typing's test of the naming
(`names-data-type-label`, `names-data-form-label`), and `named-datatype`
derives from that test the two labels and the equation of the type's name
with the name of the atom's characters, by the soundness of the equality of
trees. `datum-sound` is the soundness at a datum. Its script decides the
tests of the typing's rule in the order of the Lean development's, with the
reader's reading of a datum folded, as that development folds it: with the
reading unfolded the script, checked apart from the document, did not end
in 25 minutes, and with it folded it ends in under 5. With the imported
theorems cached, proving the document took 116 minutes and wrote a
25.6-megabyte certificate, whose replay took 64 minutes; both ran beside
other builds and checks on the same machine.
`bootstrap/proofs/datatype-folds.proofs.geb` imports the assembly
document. Its theorems `fold-sound`, `para-sound`, `iter-sound`,
`foldr-sound` and `lcase-sound` apply to a list with any number of
arguments. The first three constants take one type annotation and the last
two take two. A form with fewer annotations fails to synthesize a type.
With its annotations present, the head evaluates to a constant carrying
the kernel reader's annotations. The logical relation for that value
uses the datatype checker's types. Soundness at an application spine
then supplies soundness for the remaining arguments.
`bootstrap/proofs/datatype-lists.proofs.geb` imports the representation
and folds documents and proves the soundness at every list, the
development `datatype-lists` of
`GebTests/Prototypes/FreeTopos/DatatypeLists.lean`. For each keyword whose
form a document before proves sound, it proves that the expansion of a
list the keyword heads is that of an application (`expand-keyword-let`
and the theorems so named of the other keywords), that the typing's form
of the keyword's atom is the atom (`typing-form-let`), and that the typing
gives no type to a list the keyword heads of fewer further elements than
the form takes or of more (`type-let-short-0`, `type-let-long`). The
typing's rule at a keyword compares the list's length, a successor of the
number of elements written, with a numeral, which the inequalities of a
bitstring's successors with the numerals decide; the document adds those
with the numerals four and five (`succ-not-4`, `succ-not-5`) to those of
`normalization-base.proofs.geb`. The scripts keep folded the functions that the typing's rules
apply at the keywords' forms: with them unfolded, the scripts at a list of
more elements than the binding's and the abstraction's forms take, each
checked apart from the document, did not end in 13 minutes, and with them
folded each ends in under one. The soundness at a list of such a number
of elements holds of contradictory hypotheses (`let-short-0`, `let-long`),
by a script that depends on the number of elements alone, which the
document declares once as an abbreviation. The soundness at every list the
keyword heads (`let-list-sound`) reverts the hypothesis of the further
elements' soundness by `revert-cases` once for each element the form
takes and once more, and applies the soundness at the form where the
elements are as many as the form takes. The abstraction's keyword differs
in its expansion alone, which writes an abstraction at the form's number
of elements and an application at any other (`curried-lam-short-0`,
`expand-lam-short-0`). `empty-list-sound` is the soundness at the empty
list, which has no type, and `other-head-sound` that at a list whose
head's label is neither an atom's nor a list's, at which the expansion
writes the leaf 0. `atom-name-decided` states that a name does not name an
atom or that the atom's characters are the name's children.
`every-list-sound` is the soundness at every list, given that at its
elements, at their children, and at the lists headed by `datum`, `decode`,
`case` and `cata`, each of the last a hypothesis quantified over the
further elements, which the script instantiates by `all-elim`. Its script
decides the list empty or not, the label of the head, and at an atom each
keyword in the order of the hypotheses of `atom-application-sound`, which
it applies where none names the atom. With the imported theorems cached,
proving the document took 117 minutes and wrote a 35.5-megabyte
certificate, whose replay took 70 minutes; both ran beside other builds
and checks on the same machine.
`bootstrap/proofs/datatype-sound.proofs.geb` imports the list document.
Its theorem `every-tree-sound` retains the four keyword hypotheses of
`every-list-sound` and proves soundness at every tree. The motive of
`tree-induction` is an implication. Under the keyword hypotheses, the
node and each of its children satisfy `typing-sound-at`.
`rose-hypothesis-all` reads the induction hypothesis as a predicate
holding at every child. Under the same keyword hypotheses,
`split-child-hypotheses` then gives soundness at every child and at
each child's children. These are the two premises needed at a list node.
At an atom the proof uses `atom-sound`. A node whose label denotes
neither an atom nor a list expands to the default form, which has no type.
`bootstrap/proofs/datatype-decode.proofs.geb` imports the representation document.
Its stage equations describe how the compiler processes `(decode D t f c)`.
The erasure binds the tree once and tests it with the recognizer for `D`.
`datatype-name-parts` gives the conditions under which the reader resolves that
recognizer's name as written. Given the kernel typing of the erasure's resolved term,
`decode-typed` recovers the typing of `t` in the original context and the typings of
both branches in the context extended by the decoded tree.
`decode-body` proves convergence at the result type. On a positive test it uses the
hypothesis that a member's quotation is related at `D` to apply `f` to the bound value.
On a negative test it uses convergence of `c`.
`bootstrap/proofs/decode-case.proofs.geb` proves `decode-sound` from soundness
at `t`, `f` and `c`. The tree `t` is read in the original scope. Both branches
are read with `%e` bound to its value, while the recognizer still resolves to
its global definition. The datum document's `datum-related` supplies the
member's quotation at `D`. Applying `let-converges` to `t` and the conditional
body gives convergence of the whole erasure.
`bootstrap/proofs/datatype-case.proofs.geb` imports that document and the
folds document and proves the soundness of the walk of a clause's fields in
a case analysis, the development `datatype-case` of
`GebTests/Prototypes/FreeTopos/DatatypeCase.lean`. Of a marker's
constructors it proves that the typing's test of a constructor fails at a
label that is not the constructor's (`constructor-test-label`), that the
constructor a clause names passes its test where some constructor of its
label does (`selected-constructor`), and that the labels of clauses that
cover the constructors include each constructor's (`label-covered`), each
by induction on the constructors. The erasure writes a binding as the
application of an abstraction to the bound term: `binding-converges` is the
binding's convergence from the bound term's and the body's, and
`typed-binding` the kernel's typing of both from the binding's. The typing's
walk of a clause's variables, the constructor's test of a tree's children
and the erasure's bindings of the variables are right folds in the
compiler's sources. The document declares each as a definition
(`fields-typing`, `fields-test`, `fields-bindings`), which normalization
equates with the compiler's function at a clause's parts
(`case-fields-typing`, `constructor-fields-test`, `bindings-of-fields`), so
that the induction is stated at the variables remaining. Its script takes a
step of a fold by the fold's equations at the empty list and at a
construction (`fields-typing-nil`, `fields-typing-cons` and the theorems so
named of the other two), and keeps the folds of the lists remaining folded.
With the definitions unfolded, the equation of the expansion of the numeral
abbreviations at the bindings remaining, a rule of the script's reductions,
has the bindings' fold on its left side, and the script at a variable
before others, checked apart from the document, did not end in 11 minutes.
The script keeps folded, besides, the builders the erasure writes the
bindings with: `Datatype.sLet`, `Datatype.sHeadOf` and `Datatype.sTailOf`,
which the Lean development keeps folded, and `Datatype.sList` and the atoms
`Datatype.aT` and `Datatype.aC`. With them unfolded, that equation and the
equation of the bindings' resolution hold the bindings as trees of numerals,
and the script at an ignored variable did not end in 14 minutes; with them
folded it ends in one. The companion of a lemma whose normal form unfolds a
builder (`read-list-type`) then rewrites no term of the script's reductions,
and the script takes the lemma's instance as a hypothesis. The typing's step
and the test's step read the field types and the memberships remaining by
the case analysis of a list, whose fold at a construction holds the list
rebuilt: `rebuild-lcase`, at the types of the two steps, is a rule of the
script. The erasure holds the children remaining under a name of the
implementation's, and binds a variable to their head and that name to their
tail. For each binding it writes, of a variable and
the children, of the children alone where the variable is ignored, and of
the variable of the further children, the document proves the expansion of
the numeral abbreviations (`nums-field-step`), the reader's resolution
(`field-step-resolved`) and the convergence (`field-binding-converges`),
with the theorems so named of the other two, and of the first the kernel's
typing of the body under the two entries (`field-binding-typed`). The
expansion fixes each atom the bindings write: the atom is
excluded from the abbreviated names (`let-excluded` and the theorems so
named of the other atoms), and so unabbreviated where no numeral
abbreviation names a keyword (`excluded-unabbreviated`). The Lean
development refutes a variable named as the children by the typing's
admission of a binder's name, and a variable whose abbreviation is so named
by the kernel's typing. The document refutes both by the kernel's typing:
under such a variable the tail's term resolves at the variable, of the type
of trees (`resolve-tail-shadowed`), the kernel gives the tail of a list at a
tree no type (`tail-of-tree-untyped`), and the bindings are not both
resolved and typed (`field-step-shadowed`). A convergence's value is stated
by a predicate, the equality with a term, and `(reduce full)` does not prove
the predicate's instance at that term, a formula and not an equation of the
statement; the document proves the equality of a tree with itself once
(`value-itself`), and the scripts match it. `fields-walk-sound` is the
soundness of the walk, by induction on the fixed fields' variables: where
the typing's walk gives a type, the constructor's test holds of the
children's memberships, the reader resolves the bindings and the kernel
types their resolution, the bindings converge to a value related at the
walk's type, given the soundness of the clause's body at every context. Its
script decides the typing's tests in the order the walk makes them and
applies the induction hypothesis under the entries the bindings add, the
head child's quotation related at the field's type (`field-related`) and
the list value of the children's quotations at the lists of trees
(`children-related`). With the imported theorems cached, proving the
document took 104 minutes and wrote a 43.9-megabyte certificate, whose
replay took 66 minutes; both ran beside other builds and checks on the same
machine.
`bootstrap/proofs/datatype-den.proofs.geb` imports the case document.
Its predicate `writer-denotes` states that the reader resolves a source
expression after numeral expansion, and the resolved term converges to
the specified value. For a binary primitive, both operands remain stable
at the sum of their thresholds. The node rule uses `list-of-values` to
recover the elements of a list value and `unquote-quotations` to recover
the trees from their quotations. Both lemmas follow by list induction.
In the rule for a binding, the body denotes its value
under the bound name in the scope and the bound value in the environment.
`bootstrap/proofs/datatype-walk.proofs.geb` imports the denotation document and, for
the arithmetic of the walk's number, `datatype-case-sound.proofs.geb`.
Its `ternary-denotes` gives the denotation of a writer's form of three operands
from theirs, the evaluation of the form's term a constant number of levels above
the sum of their thresholds; the removal and the right fold are its instances.
`rest-fold` proves the fold of the test of the rest of the children by induction
on the children, from the denotation of the fold's step at every bit so far and
child's bits (`rest-body-denotes`). The step's reading does not depend on the
environment, so its term at every environment is the one read at the first.
`bootstrap/proofs/datatype-recognizer.proofs.geb` imports the walk document.
Its `data-denotes` proves the test of a list of constructors by induction on the
list, the constructors' labels unique (`uniq-tail`, `uniq-head`). The typing's
marker at a datatype's index has a large normal form, so `element-at-marker`
states the bit's denotation at a marker variable, given the writer's marker and
the typing's constructors there, and `element-denotes` instantiates it at the
marker of the index (`marker-of-at`). `fold-exact` proves the fold's
convergence by induction on trees, the children's values converging together
(`values-converge`); `binary-denotes` is the two-operand case of
`ternary-denotes`, of which the writer's fold is an instance.
A rule whose left side normalizes to a variable, as that of `lib children` at a node
of variable children does under the tree rules, applies to every term of its type, and
a reduction with it exhausted the memory of a check; the document states no such rule.
With the walk document's theorems cached, checking the document took 69 minutes, at a
peak of 13.5 gigabytes.
`bootstrap/proofs/datatype-recognizer-fold.proofs.geb` imports the recognizer
document. `step-denotes` and `recognizer-abstraction-denotes` read the body's
term once, at the empty tree, and identify it with the term read at every other
tree, as `rest-den` does; the scopes the binders extend keep the primitives'
names absent (`outside-step-child`, `outside-one-child`). The closure's first
datatype is kept by the addition of datatypes, a step of the closure and its
iteration, each by induction (`add-fold-head`, `close-fold-head`,
`iter-head`), so the bit at the first position of a tree's bits is the
datatype's (`recognizer-denotes`).
With the recognizer document's theorems cached, checking the document took 71 minutes,
at a peak of 14.7 gigabytes.
`bootstrap/proofs/datatype-constructor.proofs.geb` imports the recognizer-fold
document. `field-atom-denotes` and `rest-atom-denotes` state the denotation of
the atom of a constructor's field bound in the scope, the value the
environment holds at its index, and `field-variable-related` and
`rest-variable-related` relate that value at the field's type. A case on an
option is decided by an equation for the label of its presence test
(`both-present`, `when-present`, `then-present`). `cons-denotes` and
`node-denotes` give the denotations of the writer's list and node forms, and
`ctor-list` proves that of the writer's list of a constructor's fields by
induction on the fields (`list-of-cons`, `walk-cons`). With the imported
theorems cached, proving the document took 123 minutes and wrote a
67.3-megabyte certificate, whose replay took 87 minutes.
`bootstrap/proofs/datatype-constructor-body.proofs.geb` imports the
constructor document. The facts about the node primitive's name, its index
among the primitives, its being unbound and its being neither a numeral nor a
keyword (`node-prim-index`, `node-unbound`, `node-not-numeral`,
`node-not-keyword`), are closed and serve as rewrite rules in place of the
typing's tests of the name. `apply-two` decides the type of an application of
a type of two arrows by cases on both arguments' types, `node-typed` types the
application of the node primitive, and `body-rel` proves that the node,
coerced to the datatype and typed, denotes the quotation of a member of the
datatype related to the coercion's type. With the imported theorems cached,
proving the document took 128 minutes and wrote a 69.0-megabyte certificate,
whose replay took 81 minutes.
`bootstrap/proofs/datatype-constructor-lam.proofs.geb` imports the body
document. `erase-lam` is the erasure of an abstraction over one binder,
`read-binder-one` and `lam-read` its reading, and `den-lam-is` its denotation,
the closure of its environment over the body's resolved term. With the
imported theorems cached, proving the document took 121 minutes and wrote a
69.2-megabyte certificate, whose replay took 84 minutes.
`bootstrap/proofs/datatype-constructor-nest.proofs.geb` imports the lam
document. `ctor-nest` proves the soundness at the abstractions over a list of
binders by induction on the binders, each step (`nest-one`) relating the
closure at the arrow type by the soundness at the form in the context and the
environment extended (`closure-related`, `lookup-extended`, `index-extended`).
`body-all` is the soundness at a constructor's body, and `ctor-plain` and
`ctor-var` that of a constructor without and with a variable field. With the
imported theorems cached, proving the document took 124 minutes and wrote a
78.9-megabyte certificate, whose replay took 85 minutes.
`bootstrap/proofs/datatype-program.proofs.geb` uses the tree lemmas to
prove the checker's runs over program forms. Its `marker-partition`
names the fold in `Datatype.markersFirst`. The induction in `markers-run`
uses the tail's hypothesis at the existing markers when the head is an
ordinary form and at those markers with the head appended when it is a marker.
`bootstrap/proofs/datatype-program-read.proofs.geb` imports the program document and
`normalization-base.proofs.geb`. Its `named-atom` theorem uses the soundness of equality
to recover the head atom from a successful keyword test. The reader and typing proofs
can then reduce the clauses for that keyword.
The reader proofs use `accepted-reader-step` to recover the checks on the name and body
and the entries written by each form. In the typing proofs, splitting the fields of a
present type identifies the field bound by the match with the value of `Prelude.get`.
`bootstrap/proofs/datatype-program-expand.proofs.geb` imports the read document. Each
step of the expansion is proved by deciding the keyword tests in the order the step makes
them, refuting with a hypothesis each test a hypothesis denies, and, where the body
expands, splitting the expansion's fields as the typing proofs do.
`bootstrap/proofs/datatype-program-prefix.proofs.geb` imports the expansion document.
A run that ends without failure began without it, by the runs' preservation of failure
with the beginning's flag decided; `rev-run` names the fold that `Seq.reverse` unfolds to.
`bootstrap/proofs/datatype-program-out-step.proofs.geb` imports the prefix document.
Its `adj-out` appends forms to the forms a state that has not failed has written; the
step commutes with it through the step's conditionals (`adj-cond`), its tests decided in
the order the step makes them.
`bootstrap/proofs/datatype-program-out.proofs.geb` imports the out-step document.
`xp-run-out` is by induction on the forms, from the step's two cases, the concatenations
reassociated where the step has not failed.
`bootstrap/proofs/datatype-program-lists.proofs.geb` imports the atom document.
Each of its theorems is by induction on the list, at a construction the head the name or
the name in the rest.
`bootstrap/proofs/datatype-program-lookup.proofs.geb` imports the lists and read
documents. Its `rest-after` drops from a list as many elements as another has, and
`read-ext` is by induction on the forms, the step's terms before the rest's, reassociated.
`bootstrap/proofs/datatype-program-inv.proofs.geb` imports the lookup document. A
name indexed among names with a name after them is indexed among the names or is that
name, by induction on the names; `any-eq` names the test that a name is among names.
`bootstrap/proofs/datatype-program-kernel.proofs.geb` imports the normalization base.
Its `kc-step` and `kc-run` name the kernel check's step and fold; `kc-typed` splits the run
at the term, and the step there has not failed, its tests decided.
`bootstrap/proofs/datatype-program-plain.proofs.geb` imports the normalization base.
Its `plain-step` and `plain-run` name the test's step and fold; `plain-defined` decides the
form's keyword tests and the body's test, refuting the body's failure by the run's success.
`bootstrap/proofs/datatype-clauses.proofs.geb` imports the case document and
proves the soundness of the chain of a case analysis's clauses, the
development `datatype-clauses` of
`GebTests/Prototypes/FreeTopos/DatatypeClauses.lean`. The erasure holds the
scrutinee under a name of the implementation's and writes a clause as the
binding of the scrutinee's children remaining around the walk of the
clause's fields. `clause-sound` is the soundness at a clause whose
constructor's test the scrutinee passes, from `fields-walk-sound` at the
constructor's field types and the scrutinee's children, and `clause-at` that
at the clause whose label is the scrutinee's, where some constructor passes
its test: the typing selects the clause's constructor by the numeral of the
clause's label, and `selected-constructor` gives the test of the one
selected. The erasure of a case analysis erases the clauses' metadata before
it writes the chain, and the typing reads the metadata as written:
`erase-metadata` states that the erasure keeps the label's atom and the two
lists of variables of a clause's metadata, where the label's characters are
a numeral and the typing admits each variable as a binder, which
`walk-binders` proves of a clause whose walk gives a type.
`typed-clause-metadata` composes the two at a clause the typing gives a
type: it decides the numeral of the clause's label and the selection of one
constructor, a failure refuting the type's presence, and concludes the
numeral's presence and what `erase-metadata` does. The chain and the
typing's list of the clauses' types are folds over the metadata whose values
are functions of the bodies remaining. The document declares each as a
definition (`clauses-erasure`, `clauses-types`) with its equations at the
empty list and at a construction, and proves each equal to the compiler's
function (`erasure-of-clauses`, `clauses-typing`). `chain-sound` is the
soundness of the chain by induction on the metadata, the bodies and the
typings' results universally quantified, given the soundness of each body at
its typing (the definition `bodies-sound`, a predicate of the list of
results), that the clauses' types are one type, and that the scrutinee's
label is a clause's or an else clause follows the clauses. At no metadata
the chain is the else clause's body. At a clause before others with one body
remaining, the clause is untested: a clause after it would be typed at no
body's typing, which gives no type (`clause-untyped`), so the clause is the
last, its label is the scrutinee's by the covering, and `clause-at` applies
at the parts of its metadata that the erasure keeps
(`typed-clause-metadata`). With more bodies the clause is tested: its label
is an atom of a numeral, the numeral being present, the expansion of the
numeral abbreviations fixes the test (`nums-label-test`), the reader
resolves the test and the conditional (`label-test-resolved`,
`conditional-resolved`), the kernel types the two branches
(`typed-conditional-then`, `typed-conditional-else`), and the conditional
converges (`conditional-converges`) at the test's value
(`label-test-converges`), which is decided: `clause-at` where the labels are
equal, and the induction hypothesis at the bodies and the typings' results
remaining otherwise. The typing and the erasure compare the lengths of the
lists of bodies and of typings' results; the comparisons are decided by
lemmas on the comparison at successors (`lt-succ-succ` and the theorems
after it), whose normal forms keep the comparison folded so that their left
sides are those the script's reductions present. The equations of the two
folds keep it folded as well, the sides of a companion being in the normal
form its theorem states: with the comparison unfolded in the chain's
equation at a construction, the test that a clause is before the last body
was not decided at bodies of unknown number, and the hypothesis that the
reader resolves the chain did not reduce to the conditional's. The
hypotheses that neither list is longer than the other are the negations of
the tests' truths: the equation of a test's label with the empty bitstring
reduces, under the equations of a case that decides the test true, to an
equation of two numerals, which `absurd` does not reduce to falsity. The
script of the chain keeps folded the typing of a clause (`Typing.clauseTy`)
and the erasure's binding of a clause's variables (`Datatype.bindVars`),
with the builders of the conditional and of its test:
`typed-clause-metadata` gives what the typing decides of a clause, and
`erased-bindings` equates the bindings at the erased metadata with those at
the metadata, where the erasure keeps the lists of variables. A step that
matches a hypothesis names the equations of its case under which the
hypothesis and the goal agree, in place of every equation of the case, and
the hypothesis that the kernel types the chain's resolution is reduced once,
before the two steps that match it at the conditional's branches. With the
typing and the bindings unfolded and every step naming the equations of its
case, the script, checked apart from the document beside other checks, ended
in 1564 seconds; as written it ends in 139. Of the rules `(folded NAME…)` in
one list the first alone names the definitions kept folded, so a rule set
composed of abbreviations holds one such rule: with one in the abbreviation
of the lengths' rules, before the rule set's own, the definitions that the
latter names were unfolded, and the scripts of the chain did not end in five
minutes. After the chain the document proves `member-constructors`, that a
member of a datatype passes the test of one of the constructors of the
datatype's marker. `fold-children` states, of the kernel's fold of trees at
any step, that the fold's values at a node's children are the right fold
collecting the fold's value at each child, by which `memberships-node`
equates the memberships at a node with the markers' values under the test of
a marker's constructors, and `at-index-map` gives the element of those
values at the datatype's index. The Lean development reads that function and
the children's values off the normal form of the memberships; the document
states them. `erase-metas` states that the elements of the erasure of the
list of the clauses' metadata are the metadata's erasures; the Lean
development's lemma that no keyword names the erasure of a list follows from
the label of that erasure (`erase-list-label` of
`datatype-assembly.proofs.geb`), which the script cites. With the imported
theorems cached, proving the document took 110 minutes and wrote a
48.2-megabyte certificate, whose replay took 90 minutes; both ran beside
other builds and checks, the replay beside the pre-push checklist with its
searches of certificates, on an AArch64 host under WSL2 with sixteen logical
processors exposed (Arm Cortex-A725), on which the times of the chain's
script above were also taken.
`bootstrap/proofs/datatype-case-sound.proofs.geb` imports the clauses
document and proves the soundness at every list the keyword of case
analyses heads, the development `datatype-case-sound` of
`GebTests/Prototypes/FreeTopos/DatatypeCaseSound.lean`. The expansion reads
a list of the keyword, a scrutinee and at least one clause as the typing's
node of the datatype's atom, the scrutinee's expansion, the list of the
clauses' metadata and the clauses' bodies (`expand-case`), where the
scrutinee's expansion is present and the clauses' parts, the value of
`Datatype.clauseParts`, are present. The document restates that
function by its pieces (`clause-parts-value`), the optional metadata of a
clause being a definition of the document (`clause-metadata`); the Lean
development finds the function from a clause to its metadata in the
normal form of the parts. `clause-parts-present` states what the parts'
presence gives: the clauses' expansions are present, each clause has two
elements, the metadata are shaped as the expansion writes them, a list
whose second and third elements are lists, and the bodies are the expanded
clauses' second elements. The metadata are collected over the clauses but
an else clause, so that each clause has two elements where each but the
last has and the last has (`drop-last-all`), which the document proves by
the reversal of a list onto an accumulator (`reverse-all`,
`reverse-first`), as the function that drops a list's last element
unfolds. `clause-bodies-sound` gives the soundness at expanded forms at
each body from the soundness at the clauses' children, a clause's
expansion being decided by the cases of its label and of its elements
(`clause-body-sound`). `expanded-case-sound` is the soundness at expanded
forms at the typing's node, given that at the scrutinee and at each body.
`case-typed` decides the tests of the typing of a case analysis
(`type-case`): the datatype's form is read as a type that names the
datatype, the scrutinee has that type, and the node's type is that of the
clauses at the datatype's constructors. `case-erasure` writes the erasure
as the binding of the scrutinee around the chain of the clauses
(`erase-case`, with `erasure-of-clauses` and `erase-metas` of the clauses
document), which the expansion of the numeral abbreviations and the reader
preserve (`nums-scrutinee-binding`, `scrutinee-binding-resolved`). The
scrutinee's term converges to a value related at the datatype, which is
the quotation of a member (`related-member`, the converse of
`datum-related`), and some constructor passes its test at the member
(`member-constructors`). `clauses-converge` then discharges the hypotheses
of `chain-sound`: the typing of the clauses decides that an else clause
follows them or their labels cover the constructors' (`clauses-typing`,
`covered-label-among`); the clauses' types are present at the value of
their agreement (`agreement-all`); the erased bodies are sound at the
typing's results at the bodies (`bodies-link`), by induction on the
bodies, and as many (`lengths-agree`); the expansion of the numeral
abbreviations fixes the characters of the metadata's atoms
(`metadata-fixed`); and the names of the primitives the erasure writes are
in no scope of the context's names and are no definition's
(`children-name-unscoped` and the theorems after it). The variables and
hypotheses of a statement are read against the names of every theorem of
the development, those of the documents importing its document included,
so a document declares no theorem under a name that a statement of a
document it imports binds: `label-unscoped` and `equality-unscoped` are
hypotheses of `label-test-resolved` of the clauses document, and the
theorems of this document are named after the abbreviations of the
primitives' names. `case-analysis-sound` is
the soundness at the source form, the instance of `expanded-case-sound` at
the statement's variables (`expanded-instance`). The expansion reads a
list of the keyword and fewer elements as an application of the keyword's
atom, which may name a variable. The Lean development cites there its
theorem of applications at expanded forms. `apply-sound` of
`datatype-apply.proofs.geb` is stated at source forms, with the equation
of the expansion as a hypothesis under the tests that no keyword of the
expansion names the head, which the keyword's atom fails; the document
therefore proves the soundness at an application with the equation of the
expansion at the list itself as the hypothesis (`as-application-sound`),
by the steps of the script of `apply-sound`, the equations of the typing,
the erasure and the reader cited as theorems (`type-app`, `erase-app`,
`resolve-app`), and from it the soundness at an atom's application
(`atom-as-application-sound`), as `atom-application-sound` of
`datatype-assembly.proofs.geb` follows from `application-sound`. Neither
theorem names the keyword of case analyses.
`case-source-sound` is the soundness at every list the keyword heads,
given that at the list's elements and at their children; at a list of
fewer elements than a case analysis has it proves the equation of the
expansion by reduction and cites `atom-as-application-sound`, and
`case-headed-sound` states it in the form in which `every-tree-sound` of
`datatype-sound.proofs.geb` takes it as a hypothesis. With the imported
theorems cached, proving the document took 152 minutes and wrote a
51.9-megabyte certificate, whose replay took 93 minutes; both ran beside
proofs of other documents on the same host.
`bootstrap/proofs/datatype-cata.proofs.geb` imports the case-sound document
and proves the development `datatype-cata` of
`GebTests/Prototypes/FreeTopos/DatatypeCata.lean`, the walk of a structural
recursion's clause's fields. The typing of a clause (`Typing.cataFields`) and
the erasure's bindings of its variables are restated as right folds over the
clause's entries, each a variable and a flag whether it binds suspended
results (`cata-typing`, `cata-bindings`), the typing's test of an entry a
function kept folded (`cata-entry`). Before each fixed field the erasure
splits the suspended results remaining at the field's; a flagged field's
variable is bound to the forcing of its result, an unflagged one's to the head
of the children remaining, and the remaining children's variable to the list
of their results forced, or to the children. Each step's soundness
(`step-flagged-sound`, `step-unflagged-sound`, `step-discarded-sound`)
composes the step's resolution, the kernel's typing of each binding
(`typed-binding`) and the bindings' convergence, and `cata-walk-sound` is the
walk's soundness by induction on the entries, as `fields-walk-sound` of the
case document is the case analysis's. With the imported theorems cached,
proving the document took 131 minutes and wrote a 74.9-megabyte certificate,
whose replay took 85 minutes; both ran beside proofs of other documents on the
same host.
`bootstrap/proofs/datatype-cata-clauses.proofs.geb` proves the development
`datatype-cata-clauses` of
`GebTests/Prototypes/FreeTopos/DatatypeCataClauses.lean`. A clause's erasure
binds the split's name to the pair of the default suspended and the suspended
results, and the children remaining to the node's children, around the walk of
the clause's fields; `cata-clause-sound` proves the clause's soundness from
`cata-walk-sound` at the environment and the named context the two bindings
extend, the latter's convergence at the fourth entry of the environment
(`fourth-entry`). `cata-fields-nothing` and `cata-walk-binders` give the
walk's absence where the body's typing is absent and its admission of every
entry's variable as a binder, by induction on the entries. With the imported
theorems cached, proving the document took 140 minutes and wrote a
77.5-megabyte certificate, whose replay took 89 minutes; both ran beside
proofs of other documents on the same host.
`bootstrap/proofs/datatype-cata-chain.proofs.geb` proves the development
`datatype-cata-chain` of
`GebTests/Prototypes/FreeTopos/DatatypeCataChain.lean`. The chain is that of a
case analysis's clauses (`chain-sound` of the clauses document) at the node's
test, scope and environment, with the clause of a structural recursion
(`cata-clause-at`). The erasure fixes the entries of a clause's metadata, each
a list of an admitted variable and a numeral's flag (`erase-entry`,
`erase-entries`), so that it keeps the parts of the metadata the typing and
the erasure read (`cata-erase-meta`). An entry with a third element is refuted
at the element of its list at position 2 (`third-entry` of
`datatype-cata.proofs.geb`). The reader resolves the node's test at the node's
index in the scope of the recursion's clauses (`node-test-resolved`), and the
test converges at the third entry of the clauses' environment
(`node-test-converges`); `cata-chain` is the chain's soundness. With the
imported theorems cached, proving the document took 166 minutes and wrote an
83.1-megabyte certificate, whose replay took 106 minutes; both ran beside
proofs of other documents on the same host.
`bootstrap/proofs/datatype-cata-sound.proofs.geb` proves the development
`datatype-cata-sound` of
`GebTests/Prototypes/FreeTopos/DatatypeCataSound.lean`. The kernel's fold of
trees whose step sees the node, at a step whose value at a node is a suspended
result related at the node where the results at its children are related to
them, converges at every tree to such a result (`results-converge`, by the
induction on rose trees of the paramorphism's results, `para-results`); and
the erasure of a structural recursion, where the reader resolves it, resolves
to the kernel's term of its parts' resolutions (`cata-erasure-resolved`), each
part's absence refuting the resolution (`para-untyped` and the theorems after
it). With the imported theorems cached, proving the document took 173 minutes
and wrote an 86.3-megabyte certificate, whose replay took 106 minutes; both
ran beside proofs of other documents on the same host.
`bootstrap/proofs/datatype-cata-core.proofs.geb` proves the development
`datatype-cata-core` of `GebTests/Prototypes/FreeTopos/DatatypeCataCore.lean`.
The typing's node of a structural recursion is typed at its result type where
its clauses are (`type-cata`, `cata-typed`); its erasure is the kernel's fold
of trees whose step sees the node, applied to the unit (`erase-cata`,
`cata-node-erasure`); and the kernel types that fold's chain and scrutinee
(`cata-kernel-typed`). `expanded-cata-sound` is the soundness at expanded
forms at the node: where the soundness holds at the scrutinee and at each body
and the clauses' metadata are shaped as the expansion writes them
(`cata-metadata-fixed`), the fold converges to a value related at the result
type, the chain converging at each member of the datatype and results related
to its children (`cata-clauses-converge`). With the imported theorems cached,
proving the document took 178 minutes and wrote a 90.0-megabyte certificate,
whose replay took 108 minutes; both ran beside proofs of other documents on
the same host.
`bootstrap/proofs/datatype-cata-src.proofs.geb` proves the development
`datatype-cata-src` of `GebTests/Prototypes/FreeTopos/DatatypeCataSrc.lean`.
The expansion reads a list of the keyword, a scrutinee and at least one clause
as the typing's node of a structural recursion (`expand-cata`), where the
parts of the clauses are present; `cata-parts-present` states what their
presence gives, the metadata shaped as the expansion writes them, each entry's
flag a numeral's atom (`cata-entry-flags`, `cata-entry-shapes`).
`cata-analysis-sound` is the soundness at the source form, from
`expanded-cata-sound`; `cata-source-sound` is the soundness at every list the
keyword heads, given that at the list's elements and at their children, and
`cata-headed-sound` states it in the form in which `every-tree-sound` of
`datatype-sound.proofs.geb` takes it as a hypothesis. With the imported
theorems cached, proving the document took 138 minutes and wrote a
92.3-megabyte certificate, whose replay took 92 minutes; both ran beside
proofs of other documents on the same host.
`bootstrap/proofs/datatype-closed.proofs.geb` proves the development
`datatype-closed` of `GebTests/Prototypes/FreeTopos/DatatypeClosed.lean`. At
a number of further elements other than its form's, a list headed by the
keyword of a datum or of a decoding expands as an application
(`expand-datum-long`, `expand-decode-short-0` and the like), the expansion's
tests of its keywords at the keyword's atom decided by computation
(`datum-named-case` and the like), and the typing gives it no type, so that
the soundness at it holds, its hypotheses contradictory; at the form's number
it is the soundness of `datum-sound` or `decode-sound`. `datum-list-sound` and
`decode-list-sound` are the soundness at every list the keyword heads, given
that at the further elements, and `every-tree-sound-closed` is
`every-tree-sound` of `datatype-sound.proofs.geb` with its hypotheses
discharged by them and by `case-headed-sound` and `cata-headed-sound`. With
the theorems of the structural recursions' documents cached and those of
`datatype-lists.proofs.geb` and `datatype-sound.proofs.geb` proved again,
proving the document took 201 minutes and wrote a 101.3-megabyte certificate,
whose replay took 118 minutes, beside a run of the pre-push checklist.
The `datatype-program-*` documents from
`bootstrap/proofs/datatype-program-empty.proofs.geb` to
`bootstrap/proofs/datatype-program-closed.proofs.geb` prove the developments
of `programSoundGroups` in
`GebTests/Prototypes/FreeTopos/DatatypeProgramSound.lean`, one document to a
development, each importing its predecessor; the first imports
`datatype-closed.proofs.geb`, `datatype-constructor-nest.proofs.geb` and the
program documents `out`, `inv`, `kernel` and `plain`, whose developments the
program's soundness continues from. `step-data` of
`datatype-program-data-step.proofs.geb` is the step at a datatype's
declaration, `program-forms` of `datatype-program-sound.proofs.geb` the
soundness of a whole program given the passes' success, and `program-closed`
of `datatype-program-closed.proofs.geb` that soundness as one formula without
hypotheses. A hypothesis a step cites as a rule rewrites where its left side
is in the form the step's reduction meets, so the documents state such a
hypothesis in that form first, reducing it by the citing step's rules
(`reduce-hypothesis`) where its form as stated differs. With no theorem
taken from a cache, proving `datatype-program-closed.proofs.geb` and the
documents it imports took 989 minutes, the first two and a half hours beside
a run of the pre-push checklist, and wrote a 177.6-megabyte certificate, whose
replay took 174 minutes.

# The cache of a development
%%%
tag := "proof-cache"
%%%

`prove` and `check` take a directory of caches, here for a proof document
`Draft.proofs.geb` that names its program:

```
lake exe geb-author check --cache .lake/geb-proof-cache Draft.proofs.geb
lake exe geb-author prove --cache .lake/geb-proof-cache Draft.proofs.geb /tmp/draft.cert
```

With the option, a development is resumed from the cache of its proof
document in that directory, a file named by the document's file name and a
number of its path, and the cache is written as the run leaves it, whether
or not the development is proved. The command prints how the declarations
of the development's theorems were come by:

```
cache: 61 taken, 4 checked, 1 proved, 0 not proved
```

A cache keeps, for each theorem of the development in order, its name, its
statement, its script, the normal form its companion is to have and the
version of its document, with the sides of its companion and, where the
theorem is proved, the derivations of the theorem and of its companion,
with their transitive definition dependencies. The cache also keeps the
globals those derivations were checked with. A theorem's declarations are
come by in the first of three ways that applies.

* Taken. The cache's item at the theorem's position has its name,
  statement, script, normal form and version, and is proved; the cache is
  of the same program and globals, or every definition in the item's dependency set
  is unchanged after transport; and every theorem before it
  stands at its position in the cache with its statement and the sides of
  its companion. The primitive signature agrees, and the definitions
  reachable from the derivations and the entries they cite are those
  they were checked with. Its declarations are taken
  as they stand, with no search and no check.
* Checked. An item of the cache, at any position and of any program, has
  the theorem's name, statement, script, normal form and version, and is
  proved. A derivation cites an earlier theorem by the position of its
  entry, so the entries the item's derivation cites are renumbered to
  those of the theorems of the same names, and the checker of developments
  is given the derivation with the entries of the present development.
  Where it admits the derivation the theorem is declared with it, and the
  theorem's companion is derived again. The check computes a step's
  reduction with the definitions as they are, so that a step that unfolds
  a definition since defined otherwise is admitted where its reduction
  still reaches the terms its derivation joins.
* Proved. The theorem's script is run, as without a cache.

A theorem that is not proved, one with a hole or a step that fails, keeps
no derivation, and its script is run at each run. So a script that changes
is run again, and the theorems after it are taken, their entries standing
as they stood; a theorem stated, removed or moved before others leaves them
checked, and none is searched for again unless its derivation cites what is
no longer stated; and a statement that changes is proved again, as is a
theorem after it whose derivation no longer checks. A script that does not
change is not run again when the prover changes, its derivation standing.

A term names a definition by its position among the constants: the
library's definitions, then the program's in the program's order, then,
in version `3`, the connectives. A statement and a derivation are
therefore of one compiled program, and a cache is kept beside the program
it is of. The items of a cache of another program are read with the
definitions they name at their places in the present program, by the
names the two programs give their definitions: a definition of the
program at the position of the present definition of its name, a
connective at its position after the present definitions, and a
definition that the present program does not declare at a position that
names none. The definitions a development of version `4` declares are
read in the same way, by the names it declares them by, which a cache
keeps beside its globals: in the statements and derivations of its items,
and in their scripts and normal forms, which name such a definition by its
position among those declared. A definition declared before the others
thus leaves the theorems after it taken or checked rather than searched.
Each item's dependency set includes the definitions named by
its statement, its companion and the terms and the steps' rules in its
derivations, including the statements of cited theorems, and closes those
references under the bodies of definitions. Definitions are compared in
full after their
references are transported. An unrelated definition may change or move
without rechecking that item's derivations. A changed dependency requires
a check, and a derivation that no longer checks requires a search.
Combinator certificates, whose references use another grammar, require a
check under changed globals. The dependencies saved after reuse are
transported too, so the same conditions apply after further edits.
A source naming a definition that is no longer declared is rejected when
its statements are read.

`check` with a cache replays nothing: a theorem taken was checked by the
run that left the cache, with the same dependencies and entries, and the
others are checked as they are found. `prove` replays the certificate
before writing it, as it does without a cache, so that a certificate is
checked whatever a cache holds; proved with the cache of the same prover,
it is the certificate of a development proved without one. `prove --stage`
proves a document whose cache a development importing it is to resume
from, as `scripts/proofs.sh --cache` does: an item at any position with
the theorem's request and unchanged dependencies is taken with its
derivations renumbered, unchecked, and the certificate is not replayed,
so that the cache it leaves holds derivations that the importing
development's replay checks. A cache is no
durable artifact: its format is `geb-proof-cache/v2`, a file that does not
read, or that is of another format, theory or profile, is no cache, a
cache left by a development of another version holds no item for this
one, and deleting a cache costs a search. A development that does not
read leaves its cache as it is, and one the runner stops before its last
theorem leaves a cache of the theorems before that.

A certificate is of one compiled program as well, the program its
envelope holds, and `replay` accepts it against that program alone.
`transport` reads a certificate of another program as the items of a
cache are read, its declarations with the definitions they name at their
places in the present program, and writes the certificate of the present
program where that replays against the development:

```
lake exe geb-author transport Draft.proofs.geb /tmp/earlier.cert /tmp/draft.cert
```

It runs no script and decides nothing. Where the present program declares
no definition of a name the certificate's declarations cite, or defines
one otherwise than a derivation unfolds it, or so that a step's reduction
no longer reaches the terms its derivation joins, the development does
not replay, and nothing is written. The certificate read is left as it is.

The task `Geb: check saved file`, which the editor extension contributes,
passes `--cache` with its workspace folder's `.lake/geb-proof-cache`, and
the command of `editors/efm-langserver/config.yaml` passes
`--cache .lake/geb-proof-cache`, so that a document checked when it is
saved is searched only where it changed. The cache's items, the three
ways, the renumbering of entries and the places of definitions are in
`bootstrap/authoring.geb` (`Authoring.resume`, `Authoring.itemsFor`,
`Authoring.transport`), the files and their envelopes in
`GebHost/Authoring.lean`, and `scripts/tests/test-proof-cache.sh`
exercises them.

# Keeping the source
%%%
tag := "keeping-source"
%%%

The authoring spelling and the canonical, advanced and basic transport
encodings hold the same source document, including comments, names,
notes, examples and unknown optional fields. For example:

```
lake exe geb-author convert canonical examples/authoring/pair.manifest \
  examples/authoring/Pair.proofs.geb /tmp/pair.proofs.csexp
lake exe geb-author convert advanced examples/authoring/pair.manifest \
  /tmp/pair.proofs.csexp /tmp/pair.proofs.advanced
lake exe geb-author convert authoring examples/authoring/pair.manifest \
  /tmp/pair.proofs.advanced /tmp/pair.proofs.geb
```

The same commands work on the program source. `compile`, `prove` and
`replay` accept every spelling. The `convert` output choices are
`canonical`, `advanced` and `authoring`; the reader also accepts canonical
bytes encoded in base-64 between braces. An authoring document gets its
profile from the manifest; a strict document carries it explicitly and
must agree with the manifest. Unsupported mandatory profile features are
rejected. The existing document retraction laws apply to these documents;
conversion does not promise to keep a particular whitespace layout.

The record in `examples/authoring/record/` contains the checked program
image, its elaborated definitions, the certificate, the compiler image, canonical copies of
the program's and the proofs' source documents, and the SHA-256 digests of the inputs. The digests
pin the compiler image and emitted compiler, the authoring runner and its
source dependencies, the manifest and sources, the Lean toolchain and
dependency lockfile. `record/compiler.img` retains the exact bytes of
`bootstrap/compiler.img` used at the milestone. The certificate envelope separately identifies
its format (`geb-proof/v2` for version `1`, `geb-proof/v3` for version `2`,
`geb-proof/v4` for version `3`, `geb-proof/v5` for version `4`), theory
(`free-topos/conversion/v1`, the internal language's derivations with
the steps of conversion, a reduction named by the step that computes it;
a certificate of the theory `free-topos/base/v1`, the derivations with
no such step, is read as one of it),
document profile and exact compiled program; its declarations retain the
statements, their companions and their source names.

```
scripts/authoring.sh check
scripts/tests/test-authoring.sh
```

The first command regenerates and compares the record. Use
`scripts/authoring.sh regen` when intentionally updating it, then review
the sources and record together. `scripts/authoring.sh runtime` regenerates
only the emitted proof runner when its Geb source changes. The second
command tests conversion, metadata preservation, compilation, replay and
rejection through the command-line interface.

Edition `0` is still a pre-release edition. Keep the whole record with
work written against it. No migration to a future edition is implemented
here; its durable document, elaborated definitions and exact compiler
give that migration explicit inputs. The checker of holes in proofs, which
certifies a theorem under the obligations of its holes
({ref "typed-holes"}[Typed holes]), statements over datatypes
({ref "typed-statements"}[Statements over the datatype language]) and the
proof documents of the datatype language's soundness
({ref "datatype-atom"}[The soundness of the datatype language at an atom])
are developed apart from this record.

# Preserving a development
%%%
tag := "preserving-development"
%%%

The preservation workflow compiles a program manifest, checks its examples
and converts its documents. When supplied a proof document it also replays
the certificate. For the
development under `examples/roundtrip/`, whose manifest orders a library
and its application in separate layers:

```
python3 scripts/preserve.py record examples/roundtrip/roundtrip.manifest \
  examples/roundtrip/Roundtrip.proofs.geb /tmp/roundtrip-record
python3 scripts/preserve.py verify /tmp/roundtrip-record
python3 scripts/preserve.py check /tmp/roundtrip-record
python3 scripts/preserve.py compare /tmp/roundtrip-record \
  examples/roundtrip/roundtrip.manifest examples/roundtrip/Roundtrip.proofs.geb
```

For a code-only program, omit the proof document from both commands.

```
python3 scripts/preserve.py record examples/requests/requests.manifest /tmp/requests-record
python3 scripts/preserve.py check /tmp/requests-record
python3 scripts/preserve.py compare /tmp/requests-record examples/requests/requests.manifest
```

`geb-program/v1` retains the original and canonical program documents,
checked image, elaborated definitions, compiler inputs and host identities.
The proof document, its imports, the proof runner and the certificate are
additional artifacts of a development with proofs.

`record`, `check` and `compare` build the host executables first. Pass
`--no-build` before the subcommand to use the executables already built
in this checkout.

`record` first copies the manifest, its dependency manifests and every source in order, retaining
their original bytes and relative paths. It compiles those copies, checks
the examples and writes canonical copies of the documents. With a proof
document it also copies that document and its imports, produces a certificate
and replays it. Each record holds the checked image, the elaborated definitions,
the exact compiler image and emitted compiler, the compiler's Geb source
closure, the Lean toolchain and dependency lockfile, and the SHA-256 identities
of the native host executables. A proof record also retains the emitted proof
runner and its Geb source closure. Native executables and installed dependencies
are not copied; rebuilding a historical native host is outside this
workflow. The retained images, emitted code and source inputs are
available to a future migration.

The directory is published only after its checks succeed, by
[renaming](https://docs.python.org/3/library/os.html#os.rename) a
staged directory on the same filesystem. An existing record is never
replaced. A new record uses a new directory, so earlier inputs and results
remain available. To retain a proof that already checks, pass
`--certificate PATH` to `record`: it replays that certificate instead of
running proof search. In particular, insufficient search fuel does not
prevent recording or checking a development whose saved proof replays.

`record.json` identifies format `geb-development/v1`, the archived
manifest and proof document, the ordered source paths, and the SHA-256
digest of every other file; where the proof document imports documents the
format is `geb-development/v2`, and the record names them. `verify` checks
this inventory without Lake
or the original project. It rejects missing, modified and unlisted files,
symbolic links, paths outside the record and unsupported record formats.
These digests check integrity relative to the index; they neither
authenticate it nor establish a theorem.

`check` reads the archived sources with the current host, compares their
canonical documents, checked image and elaborated definitions with the
record, checks the examples again and replays any saved certificate.
It performs no proof search and does not regenerate the record. A moved
record therefore remains checkable after the original project is removed,
provided the current host still reads its profile and reproduces its core.
Images are compared after `geb-kernel migrate-image` validates them and
normalizes their headers: format `1` implies kernel profile `geb-kernel/v1`,
and format `2` names that profile explicitly. The migration preserves the
bit count and payload bytes, and no image of an unsupported profile is
accepted. The files and digests of the record itself remain unchanged.

`compare` performs the same compilation and replay on the supplied
current sources. It reports document changes separately: edits to
comments, notes and script budgets may preserve the checked core and
permit replay. A different compiled program, even one equivalent by a
theorem, is rejected; comparing meanings through such a theorem requires
an explicit migration. A statement changed to another true statement is
also rejected by replay. Failure leaves the record unchanged.

The committed record under `examples/roundtrip/record/` is checked and
compared with its sources by `scripts/tests/test-preservation.sh`, which
also exercises relocation, documentation changes, reuse of a saved proof,
corrupt records and failed creation. Continuous integration runs this test.
The Pair development's earlier record remains in its original format.

## Migrating a proof document
%%%
tag := "migrating-proof"
%%%

The migration from proof-source version `1` to `2` enables the latter's
document imports while retaining the existing statements and scripts.
It accepts an immutable development record produced by `preserve.py`:

```
python3 scripts/preserve.py record examples/authoring/pair.manifest \
  examples/authoring/Pair.proofs.geb /tmp/pair-v1
python3 scripts/preserve.py migrate-proof-v2 /tmp/pair-v1 /tmp/pair-v2
python3 scripts/preserve.py check /tmp/pair-v2
```

The migration verifies and checks a copy of the old record. The host
`geb-author migrate-proof-v2` changes only the proof document's version
atom, retaining its decorated tree, including names, comments and
references. Program sources, including unknown note fields, are copied
verbatim. The migrated proof uses the authoring spelling; its layout may change.
It replays the saved
certificate payload against both versions and changes its envelope from
`geb-proof/v2` to `geb-proof/v3`; it runs no proof search. These versions
share the theorem-and-companion layout and the translated program.

The new record is published after the normal record checks, with its
checked image byte-identical after header migration and its elaborated
definitions byte-identical to the old ones.
Its `migration.json` names operation `proofs/1-to-2` and the SHA-256 digest
of the predecessor's `record.json`. This receipt is included in the new
inventory. The old record remains unchanged; an existing destination is
rejected. The migrated source under the new record's `proofs/` directory
can be copied back into a working project. Keep both records.

`scripts/tests/test-proof-migration.sh` exercises a relocated archive
after deleting its original project. Its search budgets are insufficient
to regenerate the proof, while replay succeeds. Reversing the version
atom reproduces the entire old canonical decorated document; corrupt
records, rejected certificates and unsupported source versions publish
no new record. The migration establishes these checks for the accepted
development. It is neither a general preservation theorem nor a migration
between semantic editions or datatype representations.

## Migrating a saved datatype
%%%
tag := "migrating-datatype"
%%%

In `examples/value-migration/`, each manifest selects a revision of
`Signal.Light` pinned by SHA-256 in `SHA256SUMS`. A saved file has three
bytes. The first is ASCII `L`, the identifier of this datatype within the
application. The second is the encoding version, and the third is the tag.
Version 1 declares red before green. Version 2 reverses them, so simply
changing the version byte would turn red into green.

```
bash scripts/tests/test-value-migration.sh /tmp/light-upgrade
```

Use a new directory to retain both checked records and the files written
by their applications. The fixture compares the old writer's red value
with the retained `red.v1`. For each constructor, `Upgrade.migrate` reads
version 1 and writes the corresponding version 2 value. `Client.observe`
then produces the same byte as before the upgrade. An unknown datatype,
unsupported version, invalid tag or malformed envelope ends the application
before it writes its output.

The upgraded manifest selects the new dependency and adds the migration
module. The client and its envelope theorem have the same canonical source
documents. The fixture compares the elaborated definitions and transports the
old certificate with `geb-author transport` before recording the successor.

The client template (`examples/client/`) saves a datatype of its own through
the shared library. `Settings.choose` saves an order of a file's bytes, a
value of `Settings.Order`, by the library's module `Saved`, which writes the
encoding after the datatype's identifier and the encoding's version, and
`Settings.apply` reads it and writes a file's bytes in that order. The
template's previous revision is kept in `examples/client-upgrade/` with the
library at the revision it pins, each source pinned by SHA-256 in
`SHA256SUMS`, beside the setting it saved, `mirrored.v1`. The template is the
upgrade: it pins the library of its checkout, declares `Settings.reversed`
before `Settings.mirrored`, so that the tag of a saved mirrored order denotes
the reversed one, writes version 2, and adds `Upgrade.migrate`.

```
bash scripts/tests/test-client-upgrade.sh /tmp/client-upgrade
```

The test records the previous revision, checks that the record keeps each
pinned source, and places the template and the library of the checkout in a
copy of the revision, as a pin is moved. It transports the certificate,
records the successor and checks both records. Each document whose source is
unchanged is unchanged. The definitions are compared by their content
identifiers, which `geb-defs --identities` writes. A definition refers to
another by position, so the inserted constructor changes the terms of the
definitions after it, but an identifier changes only with the definition or a
definition it refers to. The upgraded client refuses the setting that the
previous revision saved, and writes from its migration the output that the
previous client writes from the original.
