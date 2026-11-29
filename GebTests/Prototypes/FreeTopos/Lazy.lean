/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebTests.Prototypes.FreeTopos.Literals -- shake: keep
public meta import GebTests.Prototypes.FreeTopos.Literals -- shake: keep
public import Geb.Prototypes.FreeTopos.Tactics.Reduction -- shake: keep
public meta import Geb.Prototypes.FreeTopos.Tactics.Reduction -- shake: keep

set_option doc.verso true in
/-!
# Reduction deciding blocked data first

Equations proved by the prover that decides first the datum a side's weak head normal form is
blocked on ({name}`Geb.FreeTopos.Tactics.byLazy`), in the library's constants: a fold of a list
variable that a hypothesis equates with the empty list or with a construction selects its case
once the equation is cut in, and the certificate is accepted by the conversion checker. Without
the hypothesis the fold is stuck and the equation is not proved, and a false equation is not
proved.

## Main definitions

* {lit}`listCtx` — the context of one list of trees.
* {lit}`fold` — a fold of the list variable.
* {lit}`proves` — whether the prover proves an equation under hypotheses, its certificate
  accepted.

## Tags

internal language, prover, tactic, normalization, test
-/

set_option doc.verso true

@[expose] public section

namespace GebTests.Prototypes.FreeTopos.Lazy

open Geb Geb.PartialHorn Geb.FreeTopos Geb.FreeTopos.Translation Geb.FreeTopos.Tactics
open GebTests.Prototypes.FreeTopos.Literals (G entries rs)
open Internal (Term Thm)

/-- The context of one list of trees. -/
def listCtx : List Tree := [list treeTy]

/-- A fold of the list variable: the empty bitstring at the empty list, and true at a
construction. -/
def fold : Term := Term.listRec bnilT trueT (v 0)

/-- Whether the prover proves the equation of two terms in {name}`listCtx` under the hypotheses,
its certificate accepted by the conversion checker. -/
def proves (Φ : List Term) (t u : Term) : Bool :=
  (byLazy G entries 0 rs 8 listCtx Φ t u).any fun d ↦
    (⟨0, listCtx, Φ, Term.eq t u⟩ : Thm).convChecks G entries [] d

#guard proves [Term.eq (v 0) (nilT treeTy)] fold bnilT
#guard proves [Term.eq (v 0) (consT treeTy (nodeT (Term.pair bnilT (nilT treeTy)))
  (nilT treeTy))] fold trueT
#guard !proves [] fold bnilT
#guard !proves [Term.eq (v 0) (nilT treeTy)] fold trueT

end GebTests.Prototypes.FreeTopos.Lazy

end
