/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import VersoManual
public import GebManual.Geb

/-! # Holes and search

The tutorial's chapter on holes: unfinished parts of a program, the obligations the compiler
reports for them, and the bounded search for their fillings.
-/

open Verso.Genre Manual
open GebManual.Geb

#doc (Manual) "Holes and search" =>
%%%
tag := "tutorial-holes"
%%%

A hole stands for a term not yet written. It is written `?NAME`, the spelling in the authoring
syntax of the form `(hole NAME)`. A program with a hole is not compiled into an image: the
compiler reports each hole with the type expected there and the variables in scope, the hole's
obligation, and a program is complete only when every hole is filled
({ref "typed-holes"}[Typed holes]). Occurrences of one name share one obligation and one
filling.

# Reporting holes

Replace the clause of `num` in `Arith.eval` by a hole:

```geb
(defn eval ((e Expr)) T
  (cata Expr T e ((num n) ?numeral) ((plus a b) (add a b)) ((times a b) (mul a b))))
```

Then

```
geb/bin/geb-author check Arith.geb
```

compiles the sources of the manifest that lists `Arith.geb`, up to that file, and reports the
hole at its line and column as `FILE:LINE:COLUMN: error: MESSAGE`, with the expected type `T`
and the variables in scope, among them `n` of type `T`. The editors read the same report
({ref "tutorial-editors"}[Editors]); VS Code also lists each obligation in its Obligations view.
For a program of the kernel's forms alone, `geb-kernel holes --manifest MANIFEST` prints the
context and type of each hole and exits with status 2 while one is open and 0 when the program
is complete.

# Searching for fillings

```
geb/bin/geb-author suggest tour.manifest 2
```

searches for fillings of the program's holes, building terms from the variables in scope, the
constructors of datatypes and the functions of the program, in the order of increasing depth of
application, up to the given number of complete assignments. Each trial fills every hole,
compiles the program and checks its examples, so that the examples are the specification: the
example `(Arith.eval Arith.sample)`, whose value is 14, admits the filling `n` and rejects the
others. The result is a JSON object written to the standard output: its `status` is `found`,
with `edits` that give for each hole its `file`, its `span` and its `replacement`, where a
filling is found, and `complete` where the program has no hole. The search writes no source.

`geb-author suggest MANIFEST BUDGET DEPTH PROOFS` also bounds the depth of application, and
takes the theorems of a proof document as further specification: a filling is reported only
where the document's theorems that name the definitions holding the holes are proved about the
filled program ({ref "tutorial-proofs"}[A first proof]). A search that finds nothing does not
show that there is no filling, only that there is none within the bounds.

# Exercises

1. Replace both branches of `Defs.classify`'s `cond` that return 1 and 2 by holes `?digit` and
   `?lower`, and read the report of `geb-author check`.
2. Run `suggest` on the program with the hole `?numeral`, and apply the edit it reports.
