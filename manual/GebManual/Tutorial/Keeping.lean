/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import VersoManual

/-! # Keeping a development

The tutorial's chapter on keeping a development reproducible: its records, their checks, and
the migration of its proof documents and saved values.
-/

open Verso.Genre Manual

#doc (Manual) "Keeping a development" =>
%%%
tag := "tutorial-keeping"
%%%

A development is a program, its proof documents and its certificates. Edition `0` is a
pre-release edition, so that a development written against it is kept with what reproduces it:
the exact compiler, the checked image, the elaborated definitions and the certificate, from
which a later host can check it, or migrate it, without the project it was written in
({ref "preserving-development"}[Preserving a development]).

# Records

`scripts/preserve.py` of a checkout writes and checks records. From the checkout's root:

```
python3 scripts/preserve.py record examples/tutorial/tour.manifest \
  examples/tutorial/Tour.proofs.geb /tmp/tour-record
python3 scripts/preserve.py verify /tmp/tour-record
python3 scripts/preserve.py check /tmp/tour-record
python3 scripts/preserve.py compare /tmp/tour-record \
  examples/tutorial/tour.manifest examples/tutorial/Tour.proofs.geb
```

`record` copies the manifest, the manifests of its layers and every source, compiles the
copies, checks the examples, proves the document and replays its certificate, and publishes the
record's directory only when every check succeeds; an existing record is never replaced. Its
`record.json` lists the SHA-256 digest of each file. `verify` checks that inventory and needs
nothing but Python. `check` compiles the archived sources with the present host, compares the
image and the definitions with the record's and replays the certificate, without proof search.
`compare` does the same for the present sources and reports which documents changed: a change
to comments, notes or budgets keeps the checked program, while a change to the compiled program
is rejected. For a program without proofs, the proof document is omitted.

`geb-author convert canonical|advanced|authoring MANIFEST INPUT OUTPUT` writes a document in
the canonical or advanced transport encoding, or back in the authoring syntax, each holding the
same source document with its comments, names and notes
({ref "keeping-source"}[Keeping the source]).

# Migrations

A proof document of an earlier version is migrated by replay, which changes only its version
and checks that its certificate still replays
({ref "migrating-proof"}[Migrating a proof document]). A value that a program saves to a file
names its datatype and the version of its encoding in the envelope of the library's module
`Saved`; a later revision that changes the datatype writes a new version and migrates the
values of the old one ({ref "migrating-datatype"}[Migrating a saved datatype]). The client
template's `Settings.geb` and `Upgrade.geb` show both halves, and
`scripts/tests/test-client-upgrade.sh` records the template's previous revision, migrates it
and checks both records.

`geb-author transport MANIFEST PROOFS CERTIFICATE OUTPUT` carries a certificate of a program to
the program after a change that keeps the definitions the certificate depends on, so that a
development's proofs survive an edit elsewhere in the program
({ref "proof-cache"}[The cache of a development]).

# Continuous integration

The client template's `check.sh` and its workflow `.github/workflows/check.yml` run, on each
change, what the tutorial runs by hand: `compile`, `prove` and `replay` with a kept cache, and
the program's runs on files. A project of its own adds the commands of its own entries to
`check.sh`.
