/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import VersoManual
public import GebManual.Geb
public import GebManual.Bibliography

/-! # A first program

The tutorial's first program: a manifest, a module with one function, its examples, and the
commands that compile it and run it on a file.
-/

open Verso.Genre Manual
open GebManual.Geb

#doc (Manual) "A first program" =>
%%%
tag := "tutorial-first-program"
%%%

The first program reads a file and writes it with its lower-case ASCII letters in upper case. A
program is a manifest and the sources it lists.

# The manifest

{gebListing "examples/tutorial/first/upper.manifest" "upper.manifest"}

A source is a sequence of forms. A form is an atom, such as `program` or `Upper.geb`, or a list
of forms in parentheses; spaces and line breaks separate atoms, and a semicolon begins a comment
that ends with the line. The notation is that of S-expressions
{citep FormalSExpr}[], as in the Lisp family of languages {citep R7RS}[].

The `program` form names the program, `upper`. The `edition` selects the language's edition,
whose compiler the release or checkout supplies, and `document` selects the syntax of the
sources, the schema of their notes and the markup of their comments. `sources` lists the
sources, relative to the manifest's directory and in the order of their declarations, and
`entries` names the definitions that a host may run, by qualified name.

# The source

{gebListing "examples/tutorial/first/upper.manifest" "Upper.geb"}

A `module` gives its declarations a namespace, here `Upper`, and its `export` list names those
that the program's other modules and its entries may use. `defn` declares a function: its name,
its parameters, each with a type, its result's type, and its body. `T` is the type of trees,
which ({ref "tutorial-trees"}[Trees and types]) also serve as numbers.

The body of `upper` is a conditional expression. Every application is written prefix, the
function first: `(lt 96 c)` is the comparison `96 < c`, whose value is 1 where it holds and 0
where it fails, and `(if TEST THEN ELSE)` takes `THEN` where the label of `TEST` is not zero.
`(sub c 32)` subtracts 32, the distance in ASCII from a lower-case letter to its upper-case
letter.

A file is the tree of label 0 whose children are the leaves of its bytes, in order. The body of
`run` takes the list of the children of its argument, `(children f)`, applies `upper` to each
element by the right fold of lists, `foldr` ({ref "tutorial-lists"}[Lists and folds]), and
builds the node of label 0 over the result, `(node 0 …)`.

A comment before a declaration documents it, and a `note` before it holds `example` forms. An
example gives two closed expressions, whose definitions are named by their qualified names; the
compiler evaluates both and rejects the program where their trees differ. The examples of a
program are therefore its tests, run whenever it is compiled.

# Compiling and running

From a directory holding the two files and a release at `geb/`:

```
geb/bin/geb-author compile upper.manifest upper.img
printf 'Hello, world\n' > hello.txt
geb/bin/geb-author run upper.manifest Upper.run hello.txt shouted.txt
cat shouted.txt
```

`compile` checks the program and its examples and writes the program's image, the tree of its
compiled definitions in a binary encoding. `run MANIFEST NAME INPUT OUTPUT` compiles the
program, applies the entry `NAME`, which must be a definition from trees to trees, to the tree of
the input file, and writes the bytes of the result, here `HELLO, WORLD` and a line feed. A
result whose children are not leaves of labels below 256 is not a file, and `run` rejects it.

A program that the compiler rejects is reported at the line and column of the declaration or
term concerned, as `FILE:LINE:COLUMN: error: MESSAGE`. A program whose example fails is
rejected too: with the second example of `upper` changed to `(example (Upper.upper 33) 34)`,
`compile` fails and writes no image.

# Exercises

1. Write a function `lower` that takes an upper-case letter, the bytes 65 to 90, to its
   lower-case letter and leaves any other byte unchanged, with examples at `65` and at `48`.
2. Write an entry `snake` that writes a file in upper case with each space, the byte 32,
   replaced by an underscore, the byte 95. Run it on `hello.txt`.
