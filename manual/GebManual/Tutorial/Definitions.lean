/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import VersoManual
public import GebManual.Geb
public import GebManual.Bibliography

/-! # Definitions and functions

The tutorial's chapter on definitions, functions, local bindings and conditionals, and the two
recursions of the kernel on trees: iteration and the fold.
-/

open Verso.Genre Manual
open GebManual.Geb

#doc (Manual) "Definitions and functions" =>
%%%
tag := "tutorial-definitions"
%%%

{gebListing "examples/tutorial/tour.manifest" "Defs.geb"}

# Definitions

`(def NAME EXPRESSION)` binds a name to the value of an expression, and
`(defn NAME ((x A) …) R BODY)` binds a name to a function of the parameters, of result type `R`;
a function without parameters is written with the empty list, `(defn NAME () R BODY)`. A
definition refers only to the definitions before it, so that a program is a sequence of
definitions in the order of their dependencies and no definition refers to itself. Recursion is
written with the kernel's recursors instead (§ Iteration and folds).

`(lam ((x A) …) BODY)` is the function of its parameters, each with its type; it is the
λ-abstraction of the λ-calculus, and a `defn` is the `def` of a `lam` together with its result
type. An application `(f a b)` applies `f` to its arguments in turn, so that `(f a)` is the
function that remains of `f` at its first argument. Functions are values: `twice` takes one as
its first argument, and `(Defs.twice Defs.square 3)` passes the definition `square`.
`(deftype NAME TYPE)` abbreviates a type.

# Local bindings and conditionals

`(let x A E BODY)` evaluates `BODY` with `x`, of type `A`, bound to the value of `E`, and
`(let* ((x A E) …) BODY)` binds each in turn, a binding in the scope of those before it.
`(cond (TEST VALUE) … (else VALUE))` takes the value of the first clause whose test has a label
other than zero, and the value of `else` where none has; it is a nest of `if` expressions.

# Iteration and folds

The kernel has a recursor for each of its inductive types, and no other recursion, so that every
program terminates. For the natural numbers it is iteration: `(iter A STEP START n)` applies
`STEP`, a function from `A` to `A`, to `START` as many times as the label of `n`. Iteration at a
type of pairs computes what primitive recursion computes, as `factorial` computes with a pair
of a counter and a product, and iteration at a type of functions computes more: the functions
of System T are those provably total in Peano arithmetic {citep AvigadFeferman1998}[].

For the trees it is the fold: `(fold A STEP t)` computes a result of type `A` for each node of
`t` from its children's, the step receiving the leaf of the node's label and the list of the
children's results. `nodes` counts the nodes of a tree, adding 1 to the sum of the children's
counts, and `depth` adds 1 to the largest of the children's depths. The fold is the unique
homomorphism from the initial algebra of trees to the algebra that `STEP` defines, the
catamorphism of the tree type. The variant `(para A STEP t)` also gives the step the node itself,
the paramorphism of {citet Meertens1992}[].

# Exercises

1. Write `sumTo`, the sum of the numbers from 0 to a number, by iteration on a pair, with
   examples at 4 and at 0.
2. Write `leaves`, the number of the leaves of a tree, by the fold of trees, with examples at
   `(quote (0 1 (2 3 4)))` and at `5`. The step's list of results is empty exactly at a leaf.
3. Write `power` by iteration at the type `(Arrow T T)` instead of at `T`: iterate the function
   that takes a function `g` to `(lam ((x T)) (mul b (g x)))`.
