/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import VersoManual
public import GebManual.Geb
import Geb.Prototypes.Kernel.Requests

/-! # Solutions

The solutions of the tutorial's exercises that ask for a definition or a theorem, with the
examples and the proofs that check them.
The module of the host's protocol is imported for the constant that a comment of the library's
module of requests names, which the check of the program's comments resolves.
-/

open Verso.Genre Manual
open GebManual.Geb

#doc (Manual) "Solutions" =>
%%%
tag := "tutorial-solutions"
%%%

The module below is the last source of the tour's program, so that the manual compiles it and
checks its examples as it builds. A solution is one definition among several that pass the
examples; another that passes them, and whose examples check, solves the exercise as well.

{gebListing "examples/tutorial/tour.manifest" "Exercises.geb"}

The theorems of the chapter on proofs, in a document that imports the tour's:

{gebProofs "examples/tutorial/tour.manifest" "Exercises.proofs.geb"}
