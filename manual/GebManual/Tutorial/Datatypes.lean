/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import VersoManual
public import GebManual.Geb
public import GebManual.Bibliography

/-! # Datatypes

The tutorial's chapter on the datatype language: declarations of datatypes, their constructors,
case analysis, structural recursion, representation and decoding, and datatypes with type
parameters.
-/

open Verso.Genre Manual
open GebManual.Geb

#doc (Manual) "Datatypes" =>
%%%
tag := "tutorial-datatypes"
%%%

A datatype names a set of trees and gives its constructors names and types. The compiler checks
the uses of each, and erases them: a value of a datatype is the tree whose label is its
constructor's position in the declaration, counted from 0, over its fields
({ref "datatype-completion"}[The datatype language's completion]). A datatype is thus the
initial algebra of a polynomial functor, presented as a subset of the trees, in the manner of
the categorical datatypes of {citet Hagino1987}[].

# A datatype of expressions

{gebListing "examples/tutorial/tour.manifest" "Arith.geb"}

`(data Expr (num T) (plus Expr Expr) (times Expr Expr))` declares the datatype `Expr` and its
three constructors, each with the types of its fields: an expression is a numeral, a sum or a
product. `(Arith.num 2)` constructs a value, and `(datum Expr D)` gives a quoted datum the type
`Expr`, the compiler checking that the datum is a member: the tree of `sample`,
`(1 (0 2) (2 (0 3) (0 4)))`, is the `plus` of the `num` of 2 and the `times` of the `num`s of 3
and 4.

`(case e ((CONSTRUCTOR x …) BODY) … (else BODY))` selects the clause of the constructor of `e`,
binding its fields; a field written `_` binds nothing. Without `else` the clauses cover every
constructor.

`(cata D R e ((CONSTRUCTOR x …) BODY) …)` is structural recursion over `D` at result type `R`: a
field of type `D` is bound to its result, and any other field to its value. In `eval` the
clause of `plus` receives the values of its two operands, so that the recursion is the fold of
the datatype, the catamorphism from its initial algebra to the algebra the clauses define.

A datatype's values are trees, but a tree is not a value of a datatype: `(rep e)` gives the
tree of a value, and `(decode D t f c)` applies `f` to `t` as a value of `D` where `t` is a
member of `D`, and gives `c` where it is not. A program receives trees from its host and decodes
them, as `evalTree` does: the tree `(3 (0 6))` has the label of no constructor of `Expr`.

# Type parameters
%%%
tag := "program-language"
%%%

An outline is either an item carrying a value or a group of outlines. The program below counts
the items in an outline supplied as a tree. In `examples/language/`, the manifest
`outline.manifest` assembles `Outline.geb` and `Report.geb` in that order.

{gebListing "examples/language/outline.manifest" "outline.manifest"}

{gebListing "examples/language/outline.manifest" "Outline.geb"}

The `data` declaration introduces a type and its constructors. The parameter `A` in
`(Outline A)` stands for the item type. An `item` holds one value of that type. The final field
marked `&` in `group` holds any number of child outlines, supplied to the constructor as a list.

The `lam` defining `singleton` binds a typed argument, and its body constructs a group with one
item. A use of a generic definition or constructor supplies its type arguments first. For
instance, `(Outline.singleton T 9)` takes the singleton function at the tree type `T` and
applies it to the leaf labelled 9.

The `case` in `valueOr` matches its argument's constructor. The `item` pattern supplies the type
parameter and binds the field to `x`. The final `else` covers the other constructor.

`cata` folds the recursive datatype into a specified result type, here `T`. In its `item`
clause the wildcard `_` ignores the payload and the result is one. In its `group` clause the
pattern repeats the constructor's `&`. The variable `ns` holds the list of counts already
computed for the children. The list fold adds them starting at zero, so an empty group has
no items.

{gebListing "examples/language/outline.manifest" "Report.geb"}

`import Outline` brings the exported names into scope. The type abbreviation `OutlineT`
fixes the parameter at `T`. A constructor's label is its zero-based position in the datatype
declaration. Thus `(0 (7))` encodes an item holding 7, and the outer `1` in `sample` encodes a
group containing an item and another group. The body of `count` applies `size` only to an
outline that `decode` has checked, and `quote` supplies the malformed tree `(0)`, an item
without its value, as raw input to the decoder.

With the three files and a release at `geb/`,
`geb/bin/geb-author compile outline.manifest outline.img` compiles the program and checks its
examples. The shared library's generic datatypes, such as `(Option A)`, are declared in the same
way ({ref "library"}[The Geb library]).

# Exercises

1. Write `swapped`, the expression with the operands of every sum and product exchanged, by
   structural recursion at result type `Expr`, with an example showing that its value is that
   of the original.
2. Declare a datatype `(Bin A)` of binary trees, whose constructors are `(tip A)` and
   `(fork (Bin A) (Bin A))`, and write the number of its tips by `cata`.
