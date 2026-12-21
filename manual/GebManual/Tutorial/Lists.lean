/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import VersoManual
public import GebManual.Geb

/-! # Lists and folds

The tutorial's chapter on lists: their constructors, their right fold and case analysis, and the
generic functions of the shared library on them.
-/

open Verso.Genre Manual
open GebManual.Geb

#doc (Manual) "Lists and folds" =>
%%%
tag := "tutorial-lists"
%%%

{gebListing "examples/tutorial/tour.manifest" "Folds.geb"}

# Constructors, the fold and the case analysis

A list of type `(List A)` is `(nil A)`, the empty list, or `(cons x xs)`, the list of a head `x`
of type `A` and a tail `xs`. `(foldr A B STEP START xs)` replaces each `cons` of `xs` by `STEP`
and the `nil` at its end by `START`, so that `(foldr T T STEP 0 (cons 1 (cons 2 (nil T))))` is
`(STEP 1 (STEP 2 0))`. It is the recursor of lists, as iteration is that of the numbers: `total`
folds addition from 0, and `copy` folds the constructors themselves, which gives the list back
({ref "tutorial-proofs"}[A first proof] proves it).

`(lcase A B xs EMPTY STEP)` is the case analysis of a list without recursion: `EMPTY` where the
list is empty, and `STEP` applied to the head and the tail where it is not. `firstOr` takes the
head where there is one.

# The library's lists

The program `tour` names the shared library as its first layer, so that its modules may import
the library's ({ref "tutorial-modules"}[Modules and the library]). `(import Lists)` brings the
exports of the library's module `Lists` into scope: `length`, `append`, `reverse`, `map`, `find`
and `nth`, each generic in the types of its elements ({ref "library"}[The Geb library]). A use
of a generic function gives the types first, so that `(map T T f xs)` is the function from trees
to trees `f` applied to each element of a list of trees, and `(reverse T xs)` reverses a list of
trees. `find` returns an optional value, of the library's type `(Option A)`, which `orElse`
resolves with a default ({ref "tutorial-datatypes"}[Datatypes]).

The program's entry is `Folds.digits`, so that

```
printf 'x1y23' > digits.txt
geb/bin/geb-author run tour.manifest Folds.digits digits.txt values.txt
od -An -tu1 values.txt
```

prints the bytes `3 2 1`.

# Exercises

1. Write `largest`, the largest label of a list, 0 for the empty list, with the right fold.
2. Write `count`, the number of the bytes of a file that `isDigit` accepts, with the library's
   `length` and a fold that omits the other bytes, or with one fold.
