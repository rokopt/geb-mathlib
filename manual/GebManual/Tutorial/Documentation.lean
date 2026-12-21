/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import VersoManual

/-! # Notes, examples and documentation

The tutorial's chapter on the documentation of a Geb program: its comments and their markup, the
examples of its notes, the check of its references, and its layout.
-/

open Verso.Genre Manual

#doc (Manual) "Notes, examples and documentation" =>
%%%
tag := "tutorial-documentation"
%%%

# Comments

A block of comment lines immediately before a form documents that form, and a block followed by
an empty line is prose of the source, as the first lines of each of the tutorial's sources are.
The text of a comment is written in a subset of the markup of Verso, the system this manual is
written in ({ref "documentation"}[Documentation]): paragraphs, code blocks, inline code, and the
roles `{geb}`, which names a declaration of the program, `{lit}`, which is literal text, `{name}`,
which names a constant of the Lean library `Geb`, and `{cite}`, which names an entry of the
repository's `docs/references.bib`. A comment writes ``{geb}`Upper.upper` `` to refer to the
function `upper` of the module `Upper`; inside a module, a name resolves as in Lean's
namespaces, to the innermost declaration of that name. Any other construct of Verso's markup is
rejected.

# Notes and examples

`(note (example E₁ E₂) …)` before a declaration attaches the examples to it. Each example is a
pair of closed expressions of type `T`, whose definitions are named by their qualified names.
`geb-author compile`, `prove` and `replay` evaluate both sides of every example and reject the
program where the two trees differ, so that the examples of a program are checked whenever it is
compiled, and a change that breaks one is rejected where the example stands. An example of a
value of a datatype compares its tree, `(rep e)`; an example of a list compares a node over it,
`(node 0 xs)`.

# Checking the comments

In a checkout,

```
lake exe geb-doc --check examples/tutorial/tour.manifest
```

checks the comments and notes of the manifest and of the sources of its program: their prose is
in the subset of the markup, and each reference resolves, to a declaration of the program, to a
constant of the `Geb` library or to an entry of the bibliography. It names each failure with the
file that holds it and exits with status 1 where there is one. A release does not hold
`geb-doc`, which reads the compiled modules of the `Geb` library.

The manual renders a program's sources by the same check: a chapter that includes a source
compiles its program, checks its examples and its comments, and renders the comments as prose
and the declarations as code, each declaration a target of the manual's links
({ref "library"}[The Geb library] is written so).

# Layout

`geb-fmt FILE…` lays out each file in place within 100 columns, keeping its comments and its
atoms' bytes, and `geb-fmt --check FILE…` changes nothing and names each file that the layout
would change, exiting with status 1 where there is one. `--manifest MANIFEST` names a manifest
and its sources in place of the files. `--chains` first writes each sequence of nested `let`
forms as one `let*` and each sequence of nested conditionals as one `cond`:

```
geb/bin/geb-fmt --check --manifest tour.manifest
geb/bin/geb-fmt --chains Defs.geb
```

# Exercises

1. Add to the comment of `Folds.digits` a reference to `Defs.classify`, check it with
   `geb-doc --check`, and then misspell it and read the failure.
2. Run `geb-fmt --check` on the tour's sources, and then join two lines of `Arith.geb` and run it
   again.
