/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import VersoManual
public import GebManual.Geb
import Geb.Prototypes.Kernel.Requests

/-! # A first proof

The tutorial's chapter on proofs: a proof document about the tour's program, its scripts, and
the commands that prove it, replay its certificate and keep its cache.
The module of the host's protocol is imported for the constant that a comment of the library's
module of requests names, which the check of the program's comments resolves.
-/

open Verso.Genre Manual
open GebManual.Geb

#doc (Manual) "A first proof" =>
%%%
tag := "tutorial-proofs"
%%%

A theorem about a Geb program is an equation between its terms, under variables and hypotheses,
and its proof is a script, which the prover written in Geb runs to find a derivation in Geb's
logic; the checker written in Geb then checks the derivation, and the certificate it writes is
replayed without search. The examples of a program test it at the arguments they give; a theorem
holds at every argument. The theorems live in a proof document beside the program's sources.

# A proof document

{gebProofs "examples/tutorial/tour.manifest" "Tour.proofs.geb"}

`(proofs 3 (program tour) THEOREM…)` is a proof document of version 3 about the program named
`tour`, the manifest of that name in the document's directory, so that a command that names
no manifest, such as `check`, proves it against `tour.manifest`. Each theorem is
`(theorem NAME STATEMENT (by SCRIPT))`. A statement is an equation
`(equal L R)`, possibly under `(forall ((x A) …) …)`; its terms are those of the kernel, with
the program's definitions under their qualified names ({ref "first-authoring"}[Writing a first
Geb development]).

`(normalize FUEL)` reduces both sides to normal form within a budget, unfolding definitions and
computing the applications of functions and the folds of lists at their constructors. It proves
`total-nil`, a closed computation, and also `total-cons`, whose sides are open: the fold of a
`cons` reduces by one step whatever the head and the tail are.

It does not prove `copy-id`, whose left side is the fold of a list variable, at which no
reduction applies. `(induction xs (y ys ih) BASE STEP)` proves it by induction on the list `xs`:
`BASE` proves the equation at the empty list, and `STEP` proves it at `(cons y ys)` under the
hypothesis `ih`, the equation at `ys`. `(reduce weak)` reduces to weak normal form, and
`(reduce-hypotheses weak (ih) (reduce weak ih))` reduces the hypothesis and then rewrites by it.
The theorem is the right fold's universal property at the constructors: the fold whose steps are
the constructors is the identity, as the identity is the unique homomorphism from the initial
algebra to itself.

# Proving and replaying

The manual proves the document as it builds. From `examples/tutorial/`:

```
geb/bin/geb-author prove tour.manifest Tour.proofs.geb tour.cert
geb/bin/geb-author replay tour.manifest Tour.proofs.geb tour.cert
```

`prove` runs each script, checks the derivation it finds, replays the result and writes the
certificate, `tour.cert`; `replay` checks the certificate against the statements and the
program without search. A change to the program, a statement or a script makes `replay` reject
the certificate, while a change to comments or notes does not. A script that fails is reported
at each step that fails, with that step's goal.

A theorem's search is kept in a cache with `--cache DIRECTORY`, so that a later run resumes the
development and searches only for the theorems that changed:

```
geb/bin/geb-author prove --cache .lake/geb-proof-cache tour.manifest Tour.proofs.geb tour.cert
```

It prints how many theorems it took from the cache, checked and proved
({ref "proof-cache"}[The cache of a development]). `geb-author check Tour.proofs.geb` proves
the document against the program it names and reports what fails at its line and column,
writing nothing, which is what the editors run.

# Holes in proofs

`?NAME` stands where a script stands. The document is then not proved, and `check` reports the
hole with its goal: the context, the hypotheses and the equation that remain to be proved at
that point. Writing `(by (induction xs (y ys ih) (reduce weak) ?step))` for `copy-id` reports
the goal of the step under the hypothesis `ih` ({ref "proof-holes"}[Holes and goals]).

The chapter {ref "first-authoring"}[Writing a first Geb development] describes the further
scripts and the statements over the datatype language, in which a statement's types are the
program's datatypes and a variable ranges over the members of one
({ref "typed-statements"}[Statements over the datatype language]).

# Exercises

1. Prove that `(Defs.twice f x)` is `(f (f x))` for every function `f` from trees to trees and
   every tree `x`, by normalization.
2. Prove that `Folds.total` of `(Folds.copy xs)` is `Folds.total` of `xs` for every list `xs`,
   by rewriting with `copy-id`: the script `(reduce weak copy-id)` rewrites by an earlier
   theorem.
