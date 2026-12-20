/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import VersoManual
public import GebManual.Geb

/-! # Modules and the library

The tutorial's chapter on modules, their imports, exports and parameters, the layers of a
program, and a project of its own that uses the shared library.
-/

open Verso.Genre Manual
open GebManual.Geb

#doc (Manual) "Modules and the library" =>
%%%
tag := "tutorial-modules"
%%%

# Modules

`(module M HEADER… BODY…)` declares the module `M`. Its header is a sequence of entries,
`(import …)` and `(parameter …)`, followed by `(export NAME…)`, which names the declarations
that other modules may use; a module without an export list exports nothing. `(import M)`
brings the exports of `M` into scope by their names, and the compiler rejects two names in scope
that clash; `(import M as N)` brings them in as `N.x` alone. Outside a module, and in the
examples of notes, a declaration is named by its qualified name, `M.x`
({ref "modules"}[Modules]).

The modules of the tour import one another in the order of the manifest: `Exercises` imports
`Upper`, `Folds` and `Arith`, which precede it, and the library's `Lists`.

A module may take parameters: sorts, operations, and certificates of propositions, which an
import supplies. The library's module of monoids declares the interface of a monoid, a carrier,
a unit and a multiplication, and a module `Fold` over a monoid whose unit is a left unit; it
imports `Fold` at the lists of trees under concatenation, supplying the name of the theorem that
proves the unit law, and names the instance `Appending`.

{gebListing "library/library.manifest" "Monoids.geb"}

A definition of a module with parameters is a morphism in the context the parameters form, and
an import substitutes the import's arguments into it, so that a theorem proved about the
module holds at every instance ({ref "proposition-parameters"}[Propositions as module
parameters], {ref "module-theorems"}[Theorems about a module]).

# Layers

A manifest lists its sources either as `(sources FILE…)` or as layers,
`(layers (library (manifest PATH)) (application FILE…))`: the sources of the library's manifest,
in its order, and then the application's. `tour.manifest` names the
shared library under `library/`, which in `examples/tutorial/` is a link to the repository's
`library/`. The compiler keeps the state after each layer in a cache when it is given one,
`--cache DIRECTORY`, and compiles again only the layers whose texts, or those of a layer before
them, changed.

A manifest's paths lie below its directory. A project of its own therefore places Geb, and
with it the library, below its manifest, at `geb/`.

# A project of its own

The directory `examples/client/` of the repository is the template of a project that uses the
library. Its manifest, `client.manifest`, names `geb/library/library.manifest` as its library
layer, and its script `check.sh` compiles the program, proves its theorems, replays their
certificate and runs its programs, as its continuous integration does. `geb/` is either a
release, which `fetch-geb.sh` places there, or a Git submodule of the repository at a revision.

For a release, copy the template into a new repository, and pin the release by its digests:

```
tag=vVERSION
assets=$(mktemp -d)
gh release download "$tag" --repo rokopt/geb-mathlib --pattern '*.tar.gz.sha256' \
  --dir "$assets"
cat "$assets"/*.tar.gz.sha256 > geb-release.sha256
printf '/geb/\n' >> .gitignore
git add geb-release.sha256 .gitignore
bash fetch-geb.sh
bash check.sh
```

For a submodule, which a project needs where it edits the library or keeps records of its
development, add the repository at `geb/` and build its executables:

```
git submodule add https://github.com/rokopt/geb-mathlib geb
git -C geb checkout REVISION
(cd geb && lake exe cache get)
lake -d geb build geb-author geb-kernel geb-fmt geb-compile geb-defs
```

`check.sh` runs `geb/bin/geb-author` where `geb/geb-release.json` exists and
`lake -d geb exe geb-author` otherwise. The template's `README.md` describes the layout, the
editor's settings and the continuous integration.

# Exercises

1. Move `Folds.isDigit` into a module `Bytes8` of its own before `Folds`, export it, and import
   it in `Folds` and `Exercises`.
2. Import the library's `Lists` as `L` in a module of the tour, and write `(L.length T xs)`.
