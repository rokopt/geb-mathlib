/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebTests.Prototypes.FreeTopos.Certified.DatatypeDeclarations
public meta import GebTests.Prototypes.FreeTopos.Certified.DatatypeDeclarations -- shake: keep
public import GebTests.Prototypes.FreeTopos.DatatypeBase
public meta import GebTests.Prototypes.FreeTopos.DatatypeBase -- shake: keep
public import GebTests.Prototypes.ProgramCommand
public import GebTests.Prototypes.FreeTopos.Certified.Basic
public meta import GebTests.Prototypes.FreeTopos.Certified.Basic -- shake: keep
meta import GebMeta -- shake: keep

set_option doc.verso true in
/-!
# The datatype language's soundness at an atom, proved in the internal language

The developments of {lit}`GebTests.Prototypes.FreeTopos.DatatypeBase`, the base and the soundness
at an atom, stored in {lit}`bootstrap/certificates/datatype-base.cert` and
{lit}`bootstrap/certificates/datatype-atom.cert`, prove in the program extended for the datatype
language's soundness the soundness at an atom: an atom that the stage-1 typing written in Geb gives
a type, and that the reader written in Geb resolves, resolves to a term whose evaluation by the
evaluator written in Geb converges to a value related at that type.

The module imports the developments' declarations
({lit}`GebTests.Prototypes.FreeTopos.Certified.DatatypeDeclarations`) and no other check. That the
developments' theorems are valid in every model of the program is proved in
{lit}`GebTests.Prototypes.FreeTopos.Certified.DatatypeValid`.

## Main statements

* {lit}`atom_proved` — the development proves the soundness at an atom.
* {lit}`proved` — the checks of the developments, which Lean's evaluator decides.

## References

* {citeKey}`Tait1967`, for the logical relation.

## Tags

internal language, logical relation, datatypes, certificate, test
-/

set_option doc.verso true

@[expose] public section

namespace GebTests.Prototypes.FreeTopos.Certified.Datatype

open Geb Geb.FreeTopos GebTests.Prototypes.FreeTopos.Datatypes

/-- Generate a single equation of the terminal element with itself using the supplied proof. -/
private def storeProof (d : Internal.ConvDeriv) : Except String (List Stored.Cert) :=
  certifyFound ⟨[], [], 0⟩ [] #[] "example"
    [("unit", fun _ _ ↦ some (⟨0, [], [], Internal.Term.eq .star .star⟩, d))]

-- A missing hypothesis is encodable by the base reader and rejected at replay.
#guard (do
  let [c] ← (storeProof (Internal.Logic.cnd (.hyp 0))).toOption | none
  let ds ← Stored.declsOfNats c.table
  pure (Internal.checkAfter ⟨[], [], 0⟩ [] ds)) == some false

-- A conversion step citing a missing theorem is rejected during generation.
#guard (storeProof (RoseTree.node (.applyMatch 0 []) [])) matches
  .error "the lemma unit does not check"

-- A conversion step reducing the left side to the right side checks during generation.
#guard (storeProof (Internal.Logic.cnd .join
  [RoseTree.node (.eval [] 8 .full) [], Internal.Logic.cnd .refl])) matches .ok [_]

set_option doc.verso false in
/-- The developments check in the extended program and the last declaration states the soundness
at an atom, as Lean's evaluator decides. -/
evaluation_axiom proved :
    provedIn extended3 (·.1.G) decls (fun (P, S, T) ↦ atomThm P S T) = true

/-- The developments prove the soundness at an atom in the extended program. -/
theorem atom_proved :
    ∃ PST, extended3 = some PST ∧ Proves PST.1.G decls (atomThm PST.1 PST.2.1 PST.2.2) :=
  provedIn_eq_true proved

end GebTests.Prototypes.FreeTopos.Certified.Datatype

end
