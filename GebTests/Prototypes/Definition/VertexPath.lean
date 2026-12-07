/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import Geb.Prototypes.Definition.VertexPath -- shake: keep
public import GebTests.Prototypes.Definition.Vertex -- shake: keep

public meta import Geb.Prototypes.Definition.VertexPath -- shake: keep
public meta import GebTests.Prototypes.Definition.Vertex -- shake: keep

set_option doc.verso true

/-!
# Examples of vertices as paths

On the subject of the vertex examples, a parameter paired with a context of two layers, the path
of each vertex lists the positions of its directions among a cell's two children, as a Nock axis
addresses a noun by the left and right children of its cells. Selection in the encoding at the
path of the lower layer gives the encoding of that layer.

## Main definitions

* {lit}`encodeSubject` encodes the subject with every label code zero.

## Tags

vertex, path, encoding, test
-/

@[expose] public section

namespace Geb.Definition.VertexPathTests

open PFunctor Geb.Kernel.Identity Geb.Definition.VertexTests
open scoped FinEnum

/-- The subject's encoding, with every label code zero. -/
def encodeSubject : RoseTree ℕ := encode (fun _ ↦ 0) (fun _ : Unit ↦ 0) subject

-- The path of a vertex lists its child positions from the root.
#guard sampleV.path = [0]
#guard contextV.path = [1]
#guard lowerV.path = [1, 1]
-- Selection at the path of the lower layer is the encoding of that layer.
#guard subtree? encodeSubject [1, 1] =
  some (encode (fun _ ↦ 0) (fun _ : Unit ↦ 0) (subterm subject lowerV))

end Geb.Definition.VertexPathTests

end
