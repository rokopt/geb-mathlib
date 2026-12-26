/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import Geb.Prototypes.RoseTree.Basic
public import Geb.Prototypes.RoseTree.Bits
public import Geb.Prototypes.RoseTree.Spine
public import Geb.Prototypes.RoseTree.Packed
public import Geb.Prototypes.RoseTree.PackedBits
public import Geb.Prototypes.RoseTree.PackedDecode
public import Geb.Prototypes.RoseTree.PackedShared
public import Geb.Prototypes.RoseTree.PackedSharedEq
public import Geb.Prototypes.RoseTree.PackedWords
public import Geb.Prototypes.RoseTree.Decorated
public import Geb.Prototypes.RoseTree.Unify

set_option doc.verso true

/-!
# Rose trees of bitstrings

The representation of the language's values: the semantic type, the
candidate representations, and their conversions; and first-order unification of rose trees
with metavariables.
-/
