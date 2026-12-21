/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import VersoManual
public import GebManual.Geb
public import GebManual.Bibliography

/-! # Trees and types

The tutorial's chapter on Geb's values, the rose trees with natural-number labels, the primitives
on them, and the types of the kernel.
-/

open Verso.Genre Manual
open GebManual.Geb

#doc (Manual) "Trees and types" =>
%%%
tag := "tutorial-trees"
%%%

Geb has one type of data, `T`, the type of rose trees whose labels are natural numbers: a tree
is a label together with a finite list of trees, its children. A leaf is a tree without
children, and a number is the leaf of that label. Every value the host reads or writes is such
a tree, and so is every program, whose terms the compiler represents as trees
({ref "values-and-labels"}[Values and labels]). The type is the initial algebra of the
polynomial functor `X ↦ ℕ × List X`, the W-type of the signature with one operation of each
arity for each natural number, its label.

The kernel's terms are those of Gödel's System T {citep Goedel1958}[] over this type, as
{citet GirardLafontTaylor1989}[] present it: simply typed λ-terms with a type of data, its
constructors, and a recursor. Every program of the kernel therefore terminates.

# Quoted trees and the primitives

The module below is the first source of the tutorial's second program, `tour.manifest`, which
the following chapters extend.

{gebListing "examples/tutorial/tour.manifest" "Basics.geb"}

A numeral is a leaf, and `(quote D)` is the tree of the datum `D`: a numeral, or a list of a
label and the data of its children. Within a datum an atom other than a numeral is the list of
the leaves of its characters' codes, so `(quote (0 hi))` is the file of the two bytes `h` and
`i`.

The primitives on trees are:

:::table +header
*
  * Primitive
  * Value
*
  * `(label t)`
  * the leaf of the label of `t`
*
  * `(arity t)`
  * the leaf of the number of the children of `t`
*
  * `(child t i)`
  * the child of `t` at the position that the label of `i` gives, counted from 0, or the leaf
    of label 0 where there is none
*
  * `(children t)`
  * the list of the children of `t`
*
  * `(node l cs)`
  * the tree of the label of `l` over the list `cs`
*
  * `(add a b)`, `(sub a b)`, `(mul a b)`
  * the leaf of the sum, the truncated difference, the product of the labels
*
  * `(div a b)`, `(mod a b)`
  * the leaf of the quotient and of the remainder of the labels; division by zero gives 0 and
    the dividend
*
  * `(eq a b)`, `(lt a b)`
  * 1 where the labels are equal, where the first is less than the second, and 0 otherwise
*
  * `(equal a b)`
  * 1 where the trees are equal, and 0 otherwise
*
  * `(log2 a)`
  * the leaf of the base-two logarithm of the label, rounded down, and 0 at 0
:::

Every primitive is total: it has a value at all its arguments, which is why `child` and `div`
take a value at the positions and divisors that have no value in mathematics. `eq` and `lt`
compare labels alone, so that `(eq (quote (3 9)) 3)` is 1; `equal` compares the whole trees.

# Types

The types of the kernel are `T`; `Unit`, whose one value is `unit`; `(Prod A B)`, whose values
are the pairs `(pair a b)` with the projections `(fst p)` and `(snd p)`; `(Arrow A B)`, the
functions from `A` to `B`; and `(List A)`, whose values are built by `(nil A)` and
`(cons x xs)`. These are the cartesian closed structure with a type of lists, and the
compiler checks every term against them. A truth value is a tree: `(if c a b)` takes `a` where
the label of `c` is not zero and `b` where it is, and `a` and `b` have one type.

The compiler rejects an ill-typed term at the term, giving the type it expected and the type it
found. The definition

```geb
(defn wrong ((p (Prod T T))) T (add p 1))
```

is rejected because `add` expects a tree where `p` is a pair.

# Exercises

1. Write a definition `third` that gives the label of the third child of a tree, and 0 for a
   tree with fewer children, with examples at `(quote (0 4 5 6 7))` and at `9`.
2. Evaluate `(child (quote (0 1 2)) 5)`, `(sub 3 5)` and `(mod 7 0)` by examples, predicting
   their values first.
