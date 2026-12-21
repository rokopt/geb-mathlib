/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import VersoManual

/-! # Installing Geb

The tutorial's chapter on the installation of Geb's tools, from a release or from a checkout of
the repository.
-/

open Verso.Genre Manual

#doc (Manual) "Installing Geb" =>
%%%
tag := "tutorial-install"
%%%

Geb's tools are five executables:

* `geb-author` compiles a program and checks the examples of its notes, runs a program on a
  file or as a program that makes requests of its host, proves and replays the theorems of a
  proof document, checks a single file for an editor, and searches for the fillings of holes;
* `geb-kernel` lists the sources and layers of a manifest, reports the holes of a kernel
  program and runs a definition of a compiled image;
* `geb-fmt` lays out Geb documents;
* `geb-compile` and `geb-defs` compile a program by the compiler written in Geb and list the
  definitions of an image, for the records of a development
  ({ref "tutorial-keeping"}[Keeping a development]).

A checkout of the repository supplies two more, which a release does not hold: `geb-doc`, the
check of a program's comments ({ref "tutorial-documentation"}[Notes, examples and
documentation]), and `scripts/preserve.py`, which writes and checks records. The editor
extensions are installed separately ({ref "tutorial-editors"}[Editors]).

# From a release

A release of Geb is a tag `vVERSION` of the repository `rokopt/geb-mathlib` on GitHub. Its
assets are an archive `geb-VERSION-PLATFORM.tar.gz` for each of the platforms `linux-x86_64`,
`linux-aarch64` and `darwin-arm64`, the file of the archive's SHA-256 digest beside it, and the
two VS Code extensions `geb-language.vsix` and `geb-paredit.vsix`. The archive holds one
directory, `geb/`, with the executables under `geb/bin/`, the shared library's sources under
`geb/library/`, and `geb/geb-release.json`, which names the release's version, platform and
revision and the digest of each executable. Neither Lean nor Lake is needed to run them.

With the GitHub command-line client `gh`, the following places a release at `geb/` in the
current directory, after checking the archive's digest:

```
tag=vVERSION
platform="$(uname -s | tr '[:upper:]' '[:lower:]')-$(uname -m)"
gh release download "$tag" --repo rokopt/geb-mathlib \
  --pattern "geb-$tag-$platform.tar.gz*"
sha256sum -c "geb-$tag-$platform.tar.gz.sha256"
tar -xzf "geb-$tag-$platform.tar.gz"
geb/bin/geb-author
```

On macOS `shasum -a 256 -c` takes the place of `sha256sum -c`. The last command prints the usage
of `geb-author` and exits with status 2. The same files are served without `gh` at
`https://github.com/rokopt/geb-mathlib/releases/download/TAG/FILE`.

A project of its own pins the release instead, so that every machine that builds it runs the
same tools. The client template of the repository, `examples/client/`, does so: its file
`geb-release.sha256` holds the digests of the archives of one release, and its script
`fetch-geb.sh` downloads the archive of the machine's platform, checks it against the pinned
digest and extracts it at `geb/`. The template's `README.md` gives the commands that create the
pin ({ref "tutorial-modules"}[Modules and the library]).

# From a checkout

A checkout builds the executables with Lean's build tool, Lake. Install `elan`, the installer of
Lean's toolchains, which reads the toolchain's version from the file `lean-toolchain` of the
checkout. Then, from the checkout's root:

```
git clone https://github.com/rokopt/geb-mathlib
cd geb-mathlib
lake exe cache get
lake build geb-author geb-kernel geb-fmt geb-compile geb-defs geb-doc
```

The first build compiles the Geb library and the parts of mathlib it imports, which
`lake exe cache get` downloads already compiled; it takes an hour or more. The default target,
`lake build` alone, builds the library without the executables. A checkout runs an executable
as `lake exe geb-author …`, which rebuilds it first where its sources changed; the commands of
this tutorial are written for a release, `geb/bin/geb-author …`, and are the same with that
prefix replaced. The repository's `CONTRIBUTING.md` lists the further tools that its checks use.

# Checking the installation

The first program of the tutorial is the file `examples/tutorial/first/upper.manifest` with
the source it names ({ref "tutorial-first-program"}[A first program]). With a release at `geb/`
and the two files in the current directory,

```
geb/bin/geb-author compile upper.manifest upper.img
```

compiles the program, checks its examples and writes its image, `upper.img`, exiting with
status 0.
