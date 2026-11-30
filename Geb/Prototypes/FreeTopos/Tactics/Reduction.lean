/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import Geb.Prototypes.FreeTopos.Internal.Provers
meta import GebMeta -- shake: keep

set_option doc.verso true in
/-!
# Proofs by reduction

Proofs of an equation of the internal language by reducing its sides with the evaluator
({name}`Geb.FreeTopos.Internal.evalC`) to a depth: to one normal form, or to normal forms whose
equation another prover proves; and by normalization through weak head normal forms with the
hypotheses as rewriting rules. Each is a certificate of the conversion checker, a reduction
named by the step of conversion that computes it. The tactics of the modules beside this one
compose them.

## Main definitions

* {lit}`byMode`, {lit}`byWeak` — the proof by reducing both sides to one normal form, at a depth
  and at the weak normal form.
* {lit}`byNF` — the proof of an equation by the proof of the equation of its sides' normal forms.
* {lit}`normH` — the proof by normalization with the hypotheses as rewriting rules.
* {lit}`blockedDatum`, {lit}`eqRules` — the datum a weak head normal form is blocked on, and the
  rewriting rules of the hypotheses' equations.
* {lit}`lazyRed` — the lazy reduction of a term, which decides first the data its weak head
  normal forms are blocked on, cutting in their equations with their normal forms.
* {lit}`byLazy` — the proof of an equation by the lazy reductions of its sides.
* {lit}`apps` — the application of a term to arguments.

## Tags

internal language, prover, tactic, normalization
-/

set_option doc.verso true

@[expose] public section

namespace Geb.FreeTopos.Tactics

open Geb.PartialHorn (Tree)
open Internal (Term NormRule Entry ConvDeriv)
open scoped FinEnum

/-- The application of a term to arguments, the first first. -/
def apps (f : Term) (xs : List Term) : Term := xs.foldl Term.app f

/-- The proof of an equation by reducing both sides to one normal form, to a depth. -/
def byMode (m : Internal.Depth) (G : Internal.Globals) (E : Array Entry) (n : ℕ)
    (rs : List NormRule) : Internal.Prover := fun Γ Φ t u ↦ do
  let (v, d₁, _) ← Internal.evalC G E n rs 4096 m Γ Φ t
  let (v', d₂, _) ← Internal.evalC G E n rs 4096 m Γ Φ u
  if v = v' then some (RoseTree.node .join [d₁, d₂]) else none

/-- The proof of an equation by reducing both sides to one weak normal form. -/
def byWeak (G : Internal.Globals) (E : Array Entry) (n : ℕ) (rs : List NormRule) :
    Internal.Prover := byMode .weak G E n rs

/-- Prove an equation by a join of two environment-machine steps, testing the proposed
certificate with the conversion checker. The machine unfolds definitions below the bound except
those listed and rewrites by the named rules. -/
def byMachine (G : Internal.Globals) (E : Array Entry) (n fuel bound : ℕ) (except : List ℕ)
    (kl kc : ℕ) (rs : List NormRule) : Internal.Prover := fun Γ Φ t u ↦
  let step := RoseTree.node (.machine fuel bound except kl kc (rs.map NormRule.unprepare)) []
  let cert : ConvDeriv := RoseTree.node .join [step, step]
  if (Internal.convCheck G E [] n cert).2 Γ Φ (Term.eq t u) then some cert else none

/-- The proof of an equation by rewriting its sides to their normal forms at a depth and proving
the rewritten equation by {lit}`p`. -/
def byNF (G : Internal.Globals) (E : Array Entry) (n : ℕ) (rs : List NormRule)
    (m : Internal.Depth) (p : Internal.Prover) : Internal.Prover := fun Γ Φ t u ↦ do
  let (t', dt, _) ← Internal.evalC G E n rs 4096 m Γ Φ t
  let (u', du, _) ← Internal.evalC G E n rs 4096 m Γ Φ u
  let q ← p Γ Φ t' u'
  pure (RoseTree.node .conv [RoseTree.node .cong [dt, du], q])

/-- Rewrite closed arithmetic at its outermost evaluable subterms. A node outside the literal
language inherits its children's rewritings by congruence. -/
def literalRewrite (j : ℕ) : Term → Term × ConvDeriv × Bool := RoseTree.para fun l cs ↦
  let t := RoseTree.node l (cs.map Prod.fst)
  match Literals.eval t with
  | some v =>
    if v.term = t then (t, Internal.cRefl) else (v.term, .node (.lit j) [], true)
  | none => (.node l (cs.map (·.2.1)), Internal.cCong (cs.map (·.2.2)))

/-- Join an equation by literal evaluation at a recorded index. The preceding reduction exposes
the arithmetic, unfolding the translation's other definitions and computing labels of leaves. -/
def byLiterals (G : Internal.Globals) (E : Array Entry) (n bound : ℕ) (ready : List ℕ) :
    Internal.Prover :=
  match ready with
  | [] => fun _ _ _ _ ↦ none
  | j :: _ =>
    let rs : List NormRule := [.rule .beta, .rule .fstPair, .rule .sndPair,
      .rule (.listNil 0), .rule (.listCons 1), .rule (.roseNode 2 0 1),
      .rule (.caseInl 5 3), .rule (.caseInr 5 4),
      .deltaBelow bound (Literals.Sym.all.map Literals.Sym.index)]
    byNF G E n rs .full fun _ _ t u ↦
      let (v, d, _) := literalRewrite j t
      let (w, e, _) := literalRewrite j u
      if v = w then some (.node .join [d, e]) else none

/-- A step of the search for the datum a weak head normal form is blocked on: below an
application's function or a projection's pair, and at a fold of lists or of natural numbers, its
datum, found. -/
def blockedStep (r : Term × Option Term) : Term × Option Term := match r with
  | (_, some X) => (Term.star, some X)
  | (t, none) => match t.label, t.children with
    | .app, f :: _ => (f, none)
    | .fst, [p] => (p, none)
    | .snd, [p] => (p, none)
    | .listRec, [_, _, X] => (Term.star, some X)
    | .natRec, [_, _, X] => (Term.star, some X)
    | _, _ => (Term.star, none)

/-- The datum a term's weak head normal form is blocked on: below the applications' functions and
the projections, the datum of a fold of lists or of natural numbers. -/
def blockedDatum (t : Term) : Option Term := (Nat.repeat blockedStep 64 (t, none)).2

/-- The rewriting rules of the equations among the hypotheses, but those of a term with itself,
which would rewrite it to itself without end. -/
def eqRules (Φ : List Term) : List NormRule :=
  (List.range Φ.length).filterMap fun i ↦
    (Φ[i]?).bind fun ψ ↦ (Internal.eqParts ψ).bind fun (t, u) ↦
      if t == u then none else some (.hyp i)

/-- The state of a lazy reduction: the hypotheses, the term reached, its reduction from the term
reduced, the equations cut in with their proofs, the first first, and whether the reduction is
stuck. -/
abbrev LazyState : Type := List Term × Term × ConvDeriv × List (Term × ConvDeriv) × Bool

/-- A step of a lazy reduction: the term reached is reduced to its weak head normal form, and
where that form is blocked on a datum whose normal form is closed and differs from it, their
equation, proved by reducing the datum, is cut in after the hypotheses, which rewrites the datum
where the next step reaches it; otherwise the reduction is stuck. -/
def lazyStep (G : Internal.Globals) (E : Array Entry) (n : ℕ) (rs : List NormRule)
    (Γ : List Tree) (s : LazyState) : Option LazyState :=
  let (Φ, t, dt, cs, stuck) := s
  if stuck then some s else do
    let rules := rs ++ eqRules Φ
    let (w, dw, _) ← Internal.evalC G E n rules 4096 .head Γ Φ t
    let dw := RoseTree.node .trans [dt, dw]
    match blockedDatum w with
    | none => some (Φ, w, dw, cs, true)
    | some X => do
      let (X', dX, _) ← Internal.evalC G E n rules 4096 .full Γ Φ X
      if X' == X || (List.range Γ.length).any (fun i ↦ Internal.uses X' i > 0) then
        some (Φ, w, dw, cs, true)
      else
        some (Φ ++ [Term.eq X X'], w, dw,
          cs ++ [(Term.eq X X', RoseTree.node .join [dX, RoseTree.node .refl []])], false)

/-- The lazy reduction of a term under hypotheses, to a number of steps ({name}`lazyStep`),
resumed each time from the weak head normal form reached, then completed to the normal form:
the hypotheses with the equations cut in, the normal form, its reduction from the term, and the
equations cut in with their proofs. -/
def lazyRed (G : Internal.Globals) (E : Array Entry) (n : ℕ) (rs : List NormRule)
    (Γ : List Tree) (fuel : ℕ) (Φ : List Term) (t : Term) :
    Option (List Term × Term × ConvDeriv × List (Term × ConvDeriv)) :=
  (Nat.repeat (·.bind (lazyStep G E n rs Γ)) fuel (some (Φ, t, RoseTree.node .refl [], [], false))
    ).bind fun (Φ', w, dw, cs, _) ↦ do
      let (r, dr, _) ← Internal.evalC G E n (rs ++ eqRules Φ') 4096 .full Γ Φ' w
      pure (Φ', r, RoseTree.node .trans [dw, dr], cs)

/-- A derivation under the cuts of equations with their proofs, the first outermost. -/
def cutAll (cs : List (Term × ConvDeriv)) (d : ConvDeriv) : ConvDeriv :=
  cs.foldr (fun c d ↦ RoseTree.node (.cut c.1) [c.2, d]) d

/-- The proof of an equation by the lazy reductions of its sides ({name}`lazyRed`), the right
side's under the equations the left side's cuts in, where they reach one normal form: the join
of the reductions under the cuts of both. -/
def byLazy (G : Internal.Globals) (E : Array Entry) (n : ℕ) (rs : List NormRule) (fuel : ℕ) :
    Internal.Prover := fun Γ Φ t u ↦ do
  let (Φt, r, dt, ct) ← lazyRed G E n rs Γ fuel Φ t
  let (_, r', du, cu) ← lazyRed G E n rs Γ fuel Φt u
  if r == r' then some (cutAll (ct ++ cu) (RoseTree.node .join [dt, du])) else none

/-- The proof by normalization, weak head normal forms first, with the hypotheses as rewriting
rules before the rules given. -/
def normH (G : Internal.Globals) (E : Array Entry) (rs : List NormRule) : Internal.Prover :=
  fun Γ Φ t u ↦ Internal.byNormW G E 0 ((List.range Φ.length).map NormRule.hyp ++ rs) 1024 Γ Φ t u

end Geb.FreeTopos.Tactics

end
