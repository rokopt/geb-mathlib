/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebTests.Prototypes.FreeTopos.Agreement.Conversion
public import GebTests.Prototypes.FreeTopos.Agreement.Translation
public import Geb.Prototypes.FreeTopos.Tactics

set_option doc.verso true in
/-!
# The tactics written in Geb

The functions of {lit}`bootstrap/free-topos/tactics.geb`, in the Lean the bootstrap compiler emits
({lit}`GebMirror.Metalogic`), agree with the tactics of the internal language
({lit}`Geb.FreeTopos.Tactics`) at every encoded input: the proofs by reduction, by induction and
case analysis, with hypotheses, by search, about the translation's trees and by cases on a member
of a datatype, each at related rules and provers, so that the tactics written in Geb construct
exactly the derivations the Lean tactics construct.

## Main definitions

* {lit}`KRel`, {lit}`MSRel` — the relations of the mirror's provers from rules, and provers from
  added rules and provers from rules, to Lean's.
* {lit}`ARel`, {lit}`IRel`, {lit}`SkipRel` — the relations of the mirror's derivations from
  hypotheses and added rules or indices, and of its predicates on variables, to Lean's.
* {lit}`encMask` — the encoding of a rewriting under a mask.

## Main statements

* {lit}`byMode_eq`, {lit}`byMachine_eq`, {lit}`byNF_eq`, {lit}`normH_eq` — the proofs by reduction
  agree.
* {lit}`byListIndWeak_eq`, {lit}`byListSplit_eq`, {lit}`bitsInd_eq` and the proofs by induction
  and case analysis beside them agree.
* {lit}`withWeakHyps_eq`, {lit}`withInsts_eq`, {lit}`withChildHyps_eq`, {lit}`byImpI_eq` and the
  proofs with hypotheses beside them agree.
* {lit}`matchesWith_eq`, {lit}`byInstsOnce_eq`, {lit}`byInsts_eq`, {lit}`byAuto_eq` — the
  instance search and the proof by search agree.
* {lit}`occRewrite_eq`, {lit}`abstractTerm_eq`, {lit}`byTreeSplit_eq`, {lit}`byAutoT_eq`,
  {lit}`byAutoC_eq`, {lit}`maskSub_eq`, {lit}`byMaskSubs_eq`, {lit}`byGeneralize_eq` — the
  tactics about the translation's trees agree.
* {lit}`byRevert_eq`, {lit}`byLabelClash_eq`, {lit}`stuckLength_eq`, {lit}`byFixed_eq`,
  {lit}`byRest_eq`, {lit}`byLabels_eq`, {lit}`byMemberCases_eq` and the lemmas beside them — the
  case analysis of a member of a datatype agrees.

## Tags

prover, tactic, internal language, agreement, mirror
-/

set_option doc.verso true

@[expose] public section

open GebMirror.Metalogic

namespace GebTests.Prototypes.FreeTopos.Agreement.Tactics

open Geb Geb.Kernel Geb.FreeTopos GebTests.Prototypes.FreeTopos.Agreement.Encode
  GebTests.Prototypes.FreeTopos.Agreement.Fold GebTests.Prototypes.FreeTopos.Agreement.Base
  GebTests.Prototypes.FreeTopos.Agreement.Language
  GebTests.Prototypes.FreeTopos.Agreement.Derivation
  GebTests.Prototypes.FreeTopos.Agreement.Prove
  GebTests.Prototypes.FreeTopos.Agreement.Provers
open Internal (Term NormRule ConvRule ConvDeriv)
open scoped FinEnum

/-- The mirror's bindings of optional values are the base's of optional trees. -/
@[template] theorem bindTh_def : «Tactics.bindTh» = «Base.bindO» := by
  funext a b
  simp only [«Tactics.bindTh», «Base.bindO», «Prelude.isSome», «Prelude.get»,
    children_eq, lcase_children_head]
  rfl

@[template, inherit_doc bindTh_def] theorem bindAT_def : «Tactics.bindAT» = «Base.bindO» := by
  funext a b
  simp only [«Tactics.bindAT», «Base.bindO», «Prelude.isSome», «Prelude.get»,
    children_eq, lcase_children_head]
  rfl

@[template, inherit_doc bindTh_def] theorem bindCT_def : «Tactics.bindCT» = «Base.bindO» := by
  funext a b
  simp only [«Tactics.bindCT», «Base.bindO», «Prelude.isSome», «Prelude.get»,
    children_eq, lcase_children_head]
  rfl

@[template, inherit_doc bindTh_def] theorem bindPW_def : «Tactics.bindPW» = «Base.bindO» := by
  funext a b
  simp only [«Tactics.bindPW», «Base.bindO», «Prelude.isSome», «Prelude.get»,
    children_eq, lcase_children_head]
  rfl

@[template, inherit_doc bindTh_def] theorem bindNW_def : «Tactics.bindNW» = «Base.bindO» := by
  funext a b
  simp only [«Tactics.bindNW», «Base.bindO», «Prelude.isSome», «Prelude.get»,
    children_eq, lcase_children_head]
  rfl

@[template, inherit_doc bindTh_def] theorem bindPM_def : «Tactics.bindPM» = «Base.bindO» := by
  funext a b
  simp only [«Tactics.bindPM», «Base.bindO», «Prelude.isSome», «Prelude.get»,
    children_eq, lcase_children_head]
  rfl

@[template, inherit_doc bindTh_def] theorem bindCM_def : «Tactics.bindCM» = «Base.bindO» := by
  funext a b
  simp only [«Tactics.bindCM», «Base.bindO», «Prelude.isSome», «Prelude.get»,
    children_eq, lcase_children_head]
  rfl

@[template, inherit_doc bindTh_def] theorem bindTM_def : «Tactics.bindTM» = «Base.bindO» := rfl

/-- The mirror's conditional's parts and masked rewritings are the nodes of their fields. -/
@[template] theorem condOf_def :
    «Tactics.condOf» = fun a b c d ↦ Const.node (leaf 0) («Theory.l4» a b c d) := rfl

@[template, inherit_doc condOf_def] theorem maskStep_def :
    «Tactics.maskStep» = fun a b c ↦ Const.node (leaf 0) («Theory.l3» a b c) := rfl

/-- The mirror's search and choice among optional masked rewritings are the base's among optional
trees. -/
@[template] theorem findMask_def : «Tactics.findMask» = «Tactics.findSomeT» := by
  funext f xs
  simp only [«Tactics.findMask», «Tactics.findSomeT», template]

@[template, inherit_doc findMask_def] theorem orMask_def : «Tactics.orMask» = «Tactics.orO» := by
  funext a b
  simp only [«Tactics.orMask», «Tactics.orO», template]

/-! The connectives. -/

/-- The mirror's truth of the connectives from an index. -/
@[simp] theorem ttL_eq (o : ℕ) :
    «Tactics.ttL» (leaf o) = encTerm (Internal.Logic.tt o) :=
  mDefn_eq o [] []

/-- The mirror's implication of the connectives from an index. -/
@[simp] theorem impL_eq (o : ℕ) (p q : Term) :
    «Tactics.impL» (leaf o) (encTerm p) (encTerm q) =
      encTerm (Internal.Logic.imp o p q) :=
  mDefn_eq (o + 2) [] [q, p]

/-- The mirror's proof of truth. -/
@[simp] theorem trueI_eq : «Tactics.trueI» = encConv Internal.Logic.trueIC := by
  simp only [«Tactics.trueI», template, Internal.Logic.trueIC, Internal.Logic.cnd, encConv_node,
    convData, ruleData, «Prover.dNode», «Theory.l2», «Language.mNode»,
    single_eq, List.map_cons, List.map_nil, node_leaf]

/-- The mirror's introduction of an implication. -/
@[simp] theorem impI_eq (j n : ℕ) (p q : Term) (d : ConvDeriv) :
    «Tactics.impI» (leaf j) (leaf n) (encTerm p) (encTerm q) (encConv d) =
      encConv (Internal.Logic.impIC j n p q d) := by
  simp only [«Tactics.impI», template, Internal.Logic.impIC, Internal.Logic.cnd, encConv_node,
    convData, ruleData, «Prover.dNode», «Theory.l2», «Theory.l3»,
    «Prelude.single», «Language.mNode», List.map_cons, List.map_nil,
    node_leaf, add_leaf]

/-! Proofs by reduction. -/

/-- The mirror's application of an encoded term to encoded arguments, the first first. -/
@[simp] theorem mApps_eq (f : Term) (xs : List Term) :
    «Tactics.apps» (encTerm f) (xs.map encTerm) = encTerm (Tactics.apps f xs) := by
  simp only [«Tactics.apps», template, foldr_eq, Tactics.apps]
  revert f
  exact xs.rec (fun _ ↦ rfl) fun x xs ih f ↦ by
    simp only [List.map_cons, List.foldr_cons, List.foldl_cons, mApp_eq]
    exact ih _

/-- The mirror's proof by reducing both sides to one normal form at a depth, at related rules. -/
theorem byMode_eq (m : Internal.Depth) (G : Internal.Globals) (E : Array Internal.Entry) (n : ℕ)
    (rs' : List Tree) (rs : List NormRule)
    (hrs : List.Forall₂ RRel rs' rs) :
    PRel («Tactics.byMode» (leaf (encDepth m)) (encGlobals G) (E.toList.map encEntry)
        (leaf n) rs')
      (Tactics.byMode m G E n rs) := fun Γ Φ t u ↦
  joinBy_eq _ _ (evalC_eq G E n rs' rs hrs 4096 m) Γ Φ t u

/-- The mirror's proof by reducing both sides to one weak normal form. -/
theorem byWeak_eq (G : Internal.Globals) (E : Array Internal.Entry) (n : ℕ)
    (rs' : List Tree) (rs : List NormRule)
    (hrs : List.Forall₂ RRel rs' rs) :
    PRel («Tactics.byWeak» (encGlobals G) (E.toList.map encEntry) (leaf n) rs')
      (Tactics.byWeak G E n rs) :=
  byMode_eq .weak G E n rs' rs hrs

/-- The mirror's environment-machine tactic returns the encoded Lean certificate exactly when
the machine joins the equation's sides. -/
theorem byMachine_eq (G : Internal.Globals) (E : Array Internal.Entry) (n fuel bound : ℕ)
    (exc : List ℕ) (kl kc : ℕ) (rs' : List Tree) (rs : List NormRule)
    (hrs : List.Forall₂ RRel rs' rs) :
    PRel («Tactics.byMachine» (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf fuel)
        (leaf bound) (exc.map leaf) (leaf kl) (leaf kc) rs')
      (Tactics.byMachine G E n fuel bound exc kl kc rs) := fun Γ Φ t u ↦ by
  let step : ConvDeriv := .node (.machine fuel bound exc kl kc (rs.map NormRule.unprepare)) []
  let cert : ConvDeriv := .node .join [step, step]
  have plain : Conversion.Plain cert := by
    have hr (a : NormRule) (j θ root m k) : a.unprepare ≠ .thmAt j θ root m k := by
      cases a <;> simp [NormRule.unprepare]
    simp [cert, step, Conversion.plain_node, Conversion.RulePlain, Conversion.Unprepared, hr]
  have h := (Conversion.convCheck_eq G E [] n cert plain).2 Γ Φ (Term.eq t u)
  simp only [«Tactics.byMachine», rulesNode_eq rs' rs hrs, mEq_eq]
  change (if («Conversion.convCheck» (encGlobals G) (E.toList.map encEntry) []
      (leaf n) (encConv cert) (leaf 1) Γ (leaf 0) (Φ.map encTerm) (encTerm (Term.eq t u))).label ≠ 0
      then «Prelude.some» (encConv cert) else «Prelude.none») = _
  simp only [List.map_nil] at h
  simp only [h, ofBool_label]
  change _ = encOpt ((if (Internal.convCheck G E [] n cert).2 Γ Φ (Term.eq t u)
      then some cert else none).map encConv)
  split <;> rfl

/-- The simplification of the mirror's tactics: the options, lists and pairs of the program, the
derivations' nodes and the terms' builders, and the given lemmas. -/
local macro "tac_simp" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [bindO_eq, mapO_eq, children_eq, RoseTree.children_node, lcase_cons, lcase_nil,
    Option.bind_eq_bind, Option.pure_def, Option.map_bind, Option.bind_map, Option.map_map,
    Option.elim_some, Option.elim_none, Option.map_some, Option.map_none, Option.bind_some,
    Option.bind_none, Function.comp_def, none_eq, some_eq, elim_encOpt, p1_encTCB, p2_encTCB,
    p1_encCB, p2_encCB, encConv_node, convData, ruleData, «Prover.dNode»,
    «Language.mNode», «Theory.l2», «Theory.l3»,
    «Theory.l4», single_eq, node_leaf, List.map_cons, List.map_nil, mapT_weaken1,
    mapT_weaken2, length_eq, List.length_map, mApp_eq, mVar_eq, weaken1_eq, weaken2_eq, mEq_eq,
    nth_eq, abstractVar_eq, List.getElem?_map, $ls,*])

/-- The mirror's proof of an equation by that of its sides' normal forms at a depth, at related
rules and a related prover. -/
theorem byNF_eq (G : Internal.Globals) (E : Array Internal.Entry) (n : ℕ)
    (rs' : List Tree) (rs : List NormRule)
    (hrs : List.Forall₂ RRel rs' rs) (m : Internal.Depth)
    (p' : List Tree → List Tree → Tree → Tree → Tree) (p : Internal.Prover) (hp : PRel p' p) :
    PRel («Tactics.byNF» (encGlobals G) (E.toList.map encEntry) (leaf n) rs'
        (leaf (encDepth m)) p')
      (Tactics.byNF G E n rs m p) := by
  have hp' : ∀ Γ Φ t u, p' Γ (Φ.map encTerm) (encTerm t) (encTerm u) =
      encOpt ((p Γ Φ t u).map encConv) := hp
  have hE : ∀ Γ Φ t, «Prover.eval» (encGlobals G) (E.toList.map encEntry) (leaf n) rs'
      (leaf 4096) (leaf (encDepth m)) Γ (Φ.map encTerm) (encTerm t) =
      encOpt ((Internal.evalC G E n rs 4096 m Γ Φ t).map encTCB) :=
    evalC_eq G E n rs' rs hrs 4096 m
  intro Γ Φ t u
  simp only [«Tactics.byNF», template, Tactics.byNF, hE]
  rcases Internal.evalC G E n rs 4096 m Γ Φ t with _ | ⟨t', dt, _⟩
  · rfl
  rcases Internal.evalC G E n rs 4096 m Γ Φ u with _ | ⟨u', du, _⟩
  · tac_simp []
  tac_simp [hp']
  rcases p Γ Φ t' u' <;> rfl

/-- Congruence of marked conversion certificates uses the base prover's constructor. -/
theorem dCong_conv (cs : List (ConvDeriv × Bool)) :
    «Prover.dCong» (cs.map encCB) = encCB (Internal.cCong cs) := by
  have ha : «Base.anyT» «Language.p2» (cs.map encCB) = ofBool (cs.any (·.2)) :=
    List.rec rfl (fun c cs ih ↦ by
      simp only [«Base.anyT», foldr_eq, List.map_cons, List.foldr_cons, List.any_cons] at ih ⊢
      rw [ih]
      rcases c with ⟨d, _ | _⟩ <;> rfl) cs
  simp only [«Prover.dCong», template, ha, Internal.cCong, mapT_eq, List.map_map,
    Function.comp_def, p1_encCB]
  cases cs.any (·.2)
  · rfl
  · have h := dNode_conv .cong (cs.map Prod.fst)
    simp only [List.map_map, Function.comp_def] at h
    simp [ofBool, encCB, ← h]
    rfl

/-- The literal rewriting written in Geb produces the same term and marked certificate. -/
theorem literalRewrite_eq (j : ℕ) (t : Term) :
    «Tactics.literalRewrite» (leaf j) (encTerm t) = encTCB (Tactics.literalRewrite j t) := by
  unfold «Tactics.literalRewrite» Tactics.literalRewrite
  refine para_enc _ _ (fun v w ↦ v = encTCB w) _ _ (fun l v xs hx ↦ ?_) t
  have hc : xs.map (fun x ↦ x.2.1) = (xs.map (fun x ↦ x.2.2)).map encTCB := by
    simpa only [List.map_map, Function.comp_def] using List.map_congr_left hx
  let nd : Term := .node l (xs.map Prod.fst)
  change (let m := «Literals.litEval» (encTerm nd)
    if («Prelude.isSome» m).label ≠ 0 then
      if (Const.equal («Prelude.get» m) (encTerm nd)).label ≠ 0 then
        «Prover.nfr» (encTerm nd) «Prover.dRefl»
      else «Prover.nfr» («Prelude.get» m) («Prover.mark» _ (leaf 1))
    else _) = _
  simp only [Literals.litEval_eq, List.map_map, Function.comp_def]
  cases he : Geb.FreeTopos.Literals.eval nd with
  | some w =>
    simp only [Option.map_some, isSome_eq, Option.isSome_some, ofBool_label, get_eq,
      equal_eq, decide_eq_true_eq, encTerm_eq_iff, ↓reduceIte]
    split <;> rfl
  | none =>
    simp only [Option.map_none, isSome_eq, Option.isSome_none, ofBool_label, hc]
    let ys := xs.map fun x ↦ x.2.2
    change «Prover.nfr» («Prover.rebuild» (encTerm nd) (ys.map encTCB))
      («Prover.dCong» («Base.mapT» «Language.p2» (ys.map encTCB))) = _
    have hcs : «Base.mapT» «Language.p2» (ys.map encTCB) = (ys.map Prod.snd).map encCB := by
      simp [mapT_eq, List.map_map, Function.comp_def]
    rw [hcs, dCong_conv]
    simp [nd, ys, «Prover.rebuild», template, encTerm_node, encTCB, encCB, List.map_map,
      Function.comp_def]

/-- The mirror joins the same equations by literal steps at the same recorded index. -/
theorem byLiterals_eq (G : Internal.Globals) (E : Array Internal.Entry) (n bound : ℕ)
    (R : List ℕ) :
    PRel («Tactics.byLiterals» (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf bound)
      (R.map leaf)) (Tactics.byLiterals G E n bound R) := by
  cases R with
  | nil => exact fun _ _ _ _ ↦ rfl
  | cons j R =>
    unfold «Tactics.byLiterals» Tactics.byLiterals
    simp only [List.map_cons, isEmpty_eq, List.isEmpty_cons, ofBool_false, label_leaf, ne_eq,
      not_true_eq_false, ↓reduceIte]
    refine byNF_eq G E n _ _ ?_ .full _ _ ?_
    · have exc : «Base.mapT» (fun row ↦ Const.child row (leaf 0)) «Literals.syms» =
          (Geb.FreeTopos.Literals.Sym.all.map Geb.FreeTopos.Literals.Sym.index).map leaf := by
        decide +kernel
      rw [exc]
      repeat' first | exact .nil | apply List.Forall₂.cons | rfl
    · intro Γ Φ t u
      apply joinBy_eq _ (fun _ _ x ↦ some (Tactics.literalRewrite j x))
      intro _ _ x
      exact congrArg (fun z ↦ encOpt (some z)) (literalRewrite_eq j x)

/-- Iterations of two steps, the first at encoded states computing the encoding of the second. -/
theorem repeat_enc {α β : Type} (e : β → α) {f : α → α} {g : β → β}
    (h : ∀ b, f (e b) = e (g b)) (n : ℕ) (b : β) : Nat.repeat f n (e b) = e (Nat.repeat g n b) :=
  Nat.rec rfl (fun _ ih ↦ by rw [Nat.repeat, ih, h]; rfl) n

/-- The encoding of the state of the search for a blocked datum. -/
def encBlocked (b : Term × Option Term) : Tree × Tree := (encTerm b.1, encOpt (b.2.map encTerm))

/-- The mirror's step of the search for a blocked datum. -/
theorem blockedStep_eq (b : Term × Option Term) :
    (fun (x1 : Tree × Tree) ↦
      if («Prelude.isSome» x1.2).label ≠ 0 then («Language.mStar», x1.2)
      else
        let x2 := x1.1
        if («Prelude.and» (Const.eq (Const.label x2) (leaf 6))
            («Base.not» («Base.isEmpty» («Language.mArgs» x2)))).label ≠ 0 then
          («Language.mArg» x2 (leaf 0), «Prelude.none»)
        else if («Language.mIs» (leaf 3) (leaf 1) x2).label ≠ 0 then
          («Language.mArg» x2 (leaf 0), «Prelude.none»)
        else if («Language.mIs» (leaf 4) (leaf 1) x2).label ≠ 0 then
          («Language.mArg» x2 (leaf 0), «Prelude.none»)
        else if («Language.mIs» (leaf 9) (leaf 3) x2).label ≠ 0 then
          («Language.mStar», «Prelude.some» («Language.mArg» x2 (leaf 2)))
        else if («Language.mIs» (leaf 8) (leaf 3) x2).label ≠ 0 then
          («Language.mStar», «Prelude.some» («Language.mArg» x2 (leaf 2)))
        else («Language.mStar», «Prelude.none»)) (encBlocked b) =
      encBlocked (Tactics.blockedStep b) := by
  obtain ⟨s, o⟩ := b
  cases o with
  | some X => simp [encBlocked, Tactics.blockedStep]
  | none =>
    obtain ⟨l, cs, rfl⟩ : ∃ l cs, s = RoseTree.node l cs :=
      ⟨s.label, s.children, (RoseTree.node_label_children s).symm⟩
    cases l <;> rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, cs⟩⟩⟩⟩ <;>
      simp [encBlocked, Tactics.blockedStep, labelData, none_eq, some_eq]

/-- The mirror finds the same datum a weak head normal form is blocked on. -/
theorem blockedDatum_eq (t : Term) :
    «Tactics.blockedDatum» (encTerm t) = encOpt ((Tactics.blockedDatum t).map encTerm) := by
  unfold «Tactics.blockedDatum» Tactics.blockedDatum
  simp only [template, iter_leaf]
  rw [show ((encTerm t, «Prelude.none») : Tree × Tree) = encBlocked (t, none) from rfl,
    repeat_enc encBlocked (g := Tactics.blockedStep) blockedStep_eq]
  simp only [encBlocked]

/-- The mirror's test that a hypothesis is an equation of two distinct terms. -/
theorem eqRuleTest_eq (φ : Term) :
    («Prelude.and» («Language.mIs» (leaf 12) (leaf 2) (encTerm φ))
      («Base.not» (Const.equal («Language.mArg» (encTerm φ) (leaf 0))
        («Language.mArg» (encTerm φ) (leaf 1))))).label ≠ 0 ↔
      ((Internal.eqParts φ).bind fun (p : Term × Term) ↦
        if p.1 == p.2 then none else some ()).isSome := by
  obtain ⟨l, cs, rfl⟩ : ∃ l cs, φ = RoseTree.node l cs :=
    ⟨φ.label, φ.children, (RoseTree.node_label_children φ).symm⟩
  cases l <;> rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;>
    simp [Internal.eqParts, labelData, «Prelude.and», «Base.not»]
  split <;> simp_all

/-- The mirror's rules of the hypotheses' equations. -/
theorem eqRules_rel (Φ : List Term) :
    List.Forall₂ RRel («Tactics.eqRules» (Φ.map encTerm)) (Tactics.eqRules Φ) := by
  simp only [«Tactics.eqRules», template, range_eq, length_eq, List.length_map, foldr_eq,
    List.foldr_map, Tactics.eqRules]
  have key : ∀ L : List ℕ, (∀ i ∈ L, i < Φ.length) →
      List.Forall₂ RRel
        (L.foldr (fun i acc ↦
          if («Prelude.and»
              («Language.mIs» (leaf 12) (leaf 2) («Prelude.at» (Φ.map encTerm) (leaf i)))
              («Base.not» (Const.equal
                («Language.mArg» («Prelude.at» (Φ.map encTerm) (leaf i)) (leaf 0))
                («Language.mArg» («Prelude.at» (Φ.map encTerm) (leaf i)) (leaf 1))))).label ≠ 0
          then «Tactics.hypRule» (leaf i) :: acc else acc) [])
        (L.filterMap fun i ↦ (Φ[i]?).bind fun ψ ↦ (Internal.eqParts ψ).bind fun (t, u) ↦
          if t == u then none else some (NormRule.hyp i)) := by
    refine List.rec (fun _ ↦ .nil) (fun i L ih hL ↦ ?_)
    have hi : i < Φ.length := hL i List.mem_cons_self
    have ih' := ih fun j hj ↦ hL j (List.mem_cons_of_mem _ hj)
    have hat : «Prelude.at» (Φ.map encTerm) (leaf i) = encTerm Φ[i] := by
      simp [at_eq, List.getD_eq_getElem?_getD, hi]
    rw [List.foldr_cons, List.filterMap_cons]
    simp only [hat, List.getElem?_eq_getElem hi, Option.bind_some]
    have ht := eqRuleTest_eq Φ[i]
    rcases hp : Internal.eqParts Φ[i] with _ | ⟨a, b⟩
    · simp only [hp, Option.bind_none, Option.isSome_none, Bool.false_eq_true, iff_false] at ht
      simp only [Option.bind_none]
      split
      · contradiction
      · exact ih'
    · simp only [hp, Option.bind_some] at ht ⊢
      by_cases hab : (a == b) = true
      · simp only [hab, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, iff_false] at ht ⊢
        split
        · contradiction
        · exact ih'
      · simp only [hab, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, iff_true] at ht ⊢
        split
        · exact .cons rfl ih'
        · contradiction
  exact key _ fun i hi ↦ List.mem_range.mp hi

/-- The mirror's rules of the hypotheses below a number. -/
theorem hypRules_rel (k : ℕ) :
    List.Forall₂ RRel («Tactics.hypRules» (leaf k))
      ((List.range k).map NormRule.hyp) := by
  simp only [«Tactics.hypRules», template, range_eq, foldr_eq, List.foldr_map]
  exact (List.range k).rec List.Forall₂.nil fun i is ih ↦ by
    simp only [List.foldr_cons, List.map_cons]
    exact List.Forall₂.cons rfl ih

/-- The mirror's appending of lists of rules. -/
@[simp] theorem appendNR_eq (xs ys : List Tree) :
    «Tactics.appendNR» xs ys = xs ++ ys := by
  simp only [«Tactics.appendNR», template, foldr_eq]
  exact xs.rec rfl fun x xs ih ↦ by rw [List.foldr_cons, ih]; rfl

/-- The mirror's proof by normalization, weak head normal forms first, with the hypotheses as
rewriting rules, at related rules. -/
theorem normH_eq (G : Internal.Globals) (E : Array Internal.Entry)
    (rs' : List Tree) (rs : List NormRule)
    (hrs : List.Forall₂ RRel rs' rs) :
    PRel («Tactics.normH» (encGlobals G) (E.toList.map encEntry) rs')
      (Tactics.normH G E rs) := fun Γ Φ t u ↦ by
  simp only [«Tactics.normH», template, Tactics.normH, length_eq, List.length_map, appendNR_eq]
  exact byNormW_eq G E 0 _ _ (List.rel_append (hypRules_rel Φ.length) hrs) 1024 Γ Φ t u

/-- The encoding of an equation cut in with its proof. -/
def encCut (c : Term × ConvDeriv) : Tree := RoseTree.node 0 [encTerm c.1, encConv c.2]

/-- The encoding of the state of a lazy reduction, a failed one's with the status two. -/
def encLS : Option Tactics.LazyState → List Tree × Tree × Tree × List Tree × Tree
  | none => ([], leaf 0, leaf 0, [], leaf 2)
  | some (Φ, t, d, cs, b) =>
    (Φ.map encTerm, encTerm t, encConv d, cs.map encCut, leaf (if b then 1 else 0))

/-- The mirror's test that a term's normal form is itself. -/
theorem lazySame_eq (X X' : Term) : decide (encTerm X' = encTerm X) = (X' == X) :=
  Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, beq_iff_eq, encTerm_inj.eq_iff])

/-- The mirror's test that a term mentions a variable of a context. -/
theorem lazyOpen_eq (X' : Term) (k : ℕ) :
    «Base.anyT» (fun x ↦ Const.lt (leaf 0) («Prover.uses» (encTerm X') x))
        ((List.range k).map leaf) =
      ofBool ((List.range k).any fun i ↦ decide (Internal.uses X' i > 0)) := by
  rw [anyT_eq _ (fun x ↦ decide (0 < Internal.uses X' x.label)) _ ?_, List.any_map]
  · rfl
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  rw [uses_eq, lt_leaf]
  rfl

/-- The mirror's step of a lazy reduction, at related rules. -/
theorem lazyStep_eq (G : Internal.Globals) (E : Array Internal.Entry) (n : ℕ)
    (rs' : List Tree) (rs : List NormRule) (hrs : List.Forall₂ RRel rs' rs) (Γ : List Tree)
    (s : Option Tactics.LazyState) :
    «Tactics.lazyStep» (encGlobals G) (E.toList.map encEntry) (leaf n) rs' Γ (encLS s) =
      encLS (s.bind (Tactics.lazyStep G E n rs Γ)) := by
  rcases s with _ | ⟨Φ, t, d, cs, _ | _⟩
  · simp [«Tactics.lazyStep», template, encLS]
  · have hR := List.rel_append hrs (eqRules_rel Φ)
    have hE : ∀ (m : Internal.Depth) (x : Term), «Prover.eval» (encGlobals G)
        (E.toList.map encEntry) (leaf n) (rs' ++ «Tactics.eqRules» (Φ.map encTerm)) (leaf 4096)
        (leaf (encDepth m)) Γ (Φ.map encTerm) (encTerm x) =
        encOpt ((Internal.evalC G E n (rs ++ Tactics.eqRules Φ) 4096 m Γ Φ x).map encTCB) :=
      fun m x ↦ evalC_eq G E n _ _ hR 4096 m Γ Φ x
    have hE0 := hE .head
    have hE3 := hE .full
    simp only [encDepth] at hE0 hE3
    simp only [«Tactics.lazyStep», template, encLS, appendNR_eq, Option.bind_some,
      Tactics.lazyStep]
    simp only [hE0]
    rcases Internal.evalC G E n (rs ++ Tactics.eqRules Φ) 4096 .head Γ Φ t with
      _ | ⟨w, dw, bw⟩
    · mirror_simp [encLS, lt_self_iff_false, decide_false]
      tac_simp [encLS]
    · mirror_simp [encLS, lt_self_iff_false, decide_false]
      tac_simp [blockedDatum_eq]
      rcases Tactics.blockedDatum w with _ | X
      · mirror_simp [encLS]
        tac_simp [encLS]
      · mirror_simp [encLS, hE3]
        rcases Internal.evalC G E n (rs ++ Tactics.eqRules Φ) 4096 .full Γ Φ X with
          _ | ⟨X', dX, bX⟩
        · mirror_simp [encLS]
        · mirror_simp [encLS]
          tac_simp [encLS, lazyOpen_eq]
          have hb : ∀ b : Bool, ((ofBool b).label != 0) = b := fun b ↦ by cases b <;> rfl
          simp only [encTerm_inj.eq_iff, ← beq_eq_decide, hb]
          split <;> simp [encCut, encConv_node, convData, ruleData]
  · simp [«Tactics.lazyStep», template, encLS, Tactics.lazyStep]

/-- The encoding of the result of a lazy reduction, a failed one's with the status two. -/
def encLR : Option (List Term × Term × ConvDeriv × List (Term × ConvDeriv)) →
    List Tree × Tree × Tree × List Tree × Tree
  | none => ([], leaf 0, leaf 0, [], leaf 2)
  | some (Φ, r, d, cs) => (Φ.map encTerm, encTerm r, encConv d, cs.map encCut, leaf 0)

/-- The mirror's lazy reduction, at related rules. -/
theorem lazyRed_eq (G : Internal.Globals) (E : Array Internal.Entry) (n : ℕ)
    (rs' : List Tree) (rs : List NormRule) (hrs : List.Forall₂ RRel rs' rs) (Γ : List Tree)
    (fuel : ℕ) (Φ : List Term) (t : Term) :
    «Tactics.lazyRed» (encGlobals G) (E.toList.map encEntry) (leaf n) rs' Γ (leaf fuel)
        (Φ.map encTerm) (encTerm t) = encLR (Tactics.lazyRed G E n rs Γ fuel Φ t) := by
  simp only [«Tactics.lazyRed», template, iter_leaf, Tactics.lazyRed]
  rw [show ((Φ.map encTerm, encTerm t, «Prover.dNode» (leaf 0) [] [], [], leaf 0) :
      List Tree × Tree × Tree × List Tree × Tree) =
      encLS (some (Φ, t, RoseTree.node .refl [], [], false)) by
        simp [encLS, encConv_node, convData, ruleData, «Prover.dNode», «Language.mNode»]]
  simp only [repeat_enc encLS (g := (·.bind (Tactics.lazyStep G E n rs Γ)))
    (lazyStep_eq G E n rs' rs hrs Γ)]
  obtain ⟨S, hS⟩ : ∃ S, Nat.repeat (fun x ↦ x.bind (Tactics.lazyStep G E n rs Γ)) fuel
      (some (Φ, t, RoseTree.node .refl [], [], false)) = S := ⟨_, rfl⟩
  simp only [hS]
  rcases S with _ | ⟨Φ', w, dw, cs, b⟩
  · mirror_simp [encLS, encLR]
    simp
  · have hE := evalC_eq G E n _ _ (List.rel_append hrs (eqRules_rel Φ')) 4096 .full Γ Φ' w
    simp only [encDepth] at hE
    have hb : ¬1 < (if b = true then 1 else 0) := by split <;> omega
    simp only [encLS, encLR, appendNR_eq, lt_leaf, hb, decide_false, Option.bind_some]
    rw [hE]
    rcases Internal.evalC G E n (rs ++ Tactics.eqRules Φ') 4096 .full Γ Φ' w with
      _ | ⟨r, dr, br⟩
    · mirror_simp [encLR]
      tac_simp [encLR]
    · mirror_simp [encLR]
      tac_simp [encLR]

/-- The mirror's derivation under the cuts of equations with their proofs. -/
theorem cutAll_eq (cs : List (Term × ConvDeriv)) (d : ConvDeriv) :
    «Tactics.cutAll» (cs.map encCut) (encConv d) = encConv (Tactics.cutAll cs d) := by
  simp only [«Tactics.cutAll», template, foldr_eq, Tactics.cutAll]
  exact cs.rec rfl fun c cs ih ↦ by
    simp only [List.map_cons, List.foldr_cons, ih]
    tac_simp [encCut]
    rfl

/-- The mirror's proof by the lazy reductions of the sides, at related rules. -/
theorem byLazy_eq (G : Internal.Globals) (E : Array Internal.Entry) (n : ℕ)
    (rs' : List Tree) (rs : List NormRule) (hrs : List.Forall₂ RRel rs' rs) (fuel : ℕ) :
    PRel («Tactics.byLazy» (encGlobals G) (E.toList.map encEntry) (leaf n) rs' (leaf fuel))
      (Tactics.byLazy G E n rs fuel) := fun Γ Φ t u ↦ by
  simp only [«Tactics.byLazy», template, Tactics.byLazy]
  rw [lazyRed_eq G E n rs' rs hrs]
  obtain ⟨A, hA⟩ : ∃ A, Tactics.lazyRed G E n rs Γ fuel Φ t = A := ⟨_, rfl⟩
  simp only [hA]
  rcases A with _ | ⟨Φt, r, dt, ct⟩
  · mirror_simp [encLR]
    simp [none_eq]
  · mirror_simp [encLR]
    rw [lazyRed_eq G E n rs' rs hrs]
    obtain ⟨B, hB⟩ : ∃ B, Tactics.lazyRed G E n rs Γ fuel Φt u = B := ⟨_, rfl⟩
    simp only [hB]
    rcases B with _ | ⟨Φu, r', du, cu⟩
    · mirror_simp [encLR, hB]
      simp [hB, none_eq]
    · mirror_simp [encLR, hB]
      tac_simp []
      rw [show RoseTree.node 18 [RoseTree.node 0 [], encConv dt, encConv du] =
          encConv (RoseTree.node .join [dt, du]) by simp [encConv_node, convData, ruleData],
        ← List.map_append, cutAll_eq]
      by_cases h : r = r' <;> simp [h, hB]

/-! Proofs by induction and case analysis. -/

/-- The mirror's prover under new variables of the statement's arguments, at a related prover. -/
theorem funExts_eq (k : ℕ) (G : Internal.Globals)
    (p' : List Tree → List Tree → Tree → Tree → Tree) (p : Internal.Prover) (hp : PRel p' p) :
    PRel («Tactics.funExts» (leaf k) (encGlobals G) p') (Tactics.funExts k G p) := by
  simp only [«Tactics.funExts», template, iter_leaf, Tactics.funExts]
  exact Nat.rec hp (fun k ih ↦ by
    rw [Nat.repeat, List.replicate_succ, List.foldr_cons]
    exact byFunExt_eq G 0 _ _ ih) k

/-- The mirror's proof by induction on a list in the form of the uniqueness of its fold, each
premise by weak reduction, at related rules. -/
theorem byListIndWeak_eq (G : Internal.Globals) (E : Array Internal.Entry) (n : ℕ) (s : Term)
    (rs' : List Tree) (rs : List NormRule)
    (hrs : List.Forall₂ RRel rs' rs) :
    PRel («Tactics.byListIndWeak» (encGlobals G) (E.toList.map encEntry) (leaf n)
        (encTerm s) rs')
      (Tactics.byListIndWeak G E n s rs) := by
  have hW : ∀ Γ Φ t u, «Tactics.byWeak» (encGlobals G) (E.toList.map encEntry)
      (leaf n) rs' Γ (Φ.map encTerm) (encTerm t) (encTerm u) =
      encOpt ((Tactics.byWeak G E n rs Γ Φ t u).map encConv) := byWeak_eq G E n rs' rs hrs
  intro Γ Φ t u
  rcases Γ with _ | ⟨c, Γ'⟩
  · rfl
  simp only [«Tactics.byListIndWeak», template, Tactics.byListIndWeak, listPart_eq]
  tac_simp []
  rcases Internal.listPart c with _ | a
  · rfl
  tac_simp [lowerHyps_eq]
  rcases Internal.lowerHyps G n Γ' Φ with _ | Φ'
  · rfl
  tac_simp [hW, instAt_eq, listConsAt_eq, weakenElem_eq, subst_atVar0]
  simp only [Option.map_eq_bind, Function.comp_def]

/-- The mirror's proof by induction on a rose tree alone in the form of the uniqueness of its
fold, each premise by a related prover. -/
theorem byRoseIndWith_eq (G : Internal.Globals) (n : ℕ) (s : Term)
    (p' : List Tree → List Tree → Tree → Tree → Tree) (p : Internal.Prover) (hp : PRel p' p) :
    PRel («Tactics.byRoseIndWith» (encGlobals G) (leaf n) (encTerm s) p')
      (Tactics.byRoseIndWith G n s p) := by
  have hp' : ∀ Γ t u, p' Γ [] (encTerm t) (encTerm u) = encOpt ((p Γ [] t u).map encConv) :=
    fun Γ t u ↦ hp Γ [] t u
  intro Γ Φ t u
  rcases Γ with _ | ⟨r, _ | ⟨r', Γ'⟩⟩ <;>
    simp only [«Tactics.byRoseIndWith», template, Tactics.byRoseIndWith]
  · rfl
  · mirror_simp [roseLabel_eq, typeIn_eq, Theory.mirror_list, «Theory.l4»,
      «Theory.l2», Option.bind_eq_bind]
    rcases Internal.roseParts r with _ | ⟨a, f⟩
    · rfl
    rcases Internal.typeIn G n [r] t with _ | C
    · rfl
    tac_simp [roseNodeAt_eq, roseMapAt_eq, subst_atVar0, hp']
    simp only [Option.map_eq_bind, Function.comp_def]
  · mirror_simp [beq_iff_eq, Nat.reduceEqDiff, none_eq]

/-- The mirror's derivation of an equation from the equation of its sides' abstractions over a
term, by applying them to the term. -/
theorem applyAbs_eq (x : Term) (k : ℕ) (F H : Term) (d : ConvDeriv) :
    «Tactics.applyAbs» (encTerm x) (leaf k) (encTerm F) (encTerm H) (encConv d) =
      encConv (RoseTree.node (.cut (Term.eq F H)) [d, RoseTree.node
        (.convFrom (Term.eq (Term.app F x) (Term.app H x)))
        [RoseTree.node .cong [RoseTree.node .beta [], RoseTree.node .beta []],
          RoseTree.node .join [RoseTree.node .cong [RoseTree.node (.rwHyp k false) [],
            RoseTree.node .refl []], RoseTree.node .refl []]]]) := by
  simp only [«Tactics.applyAbs», template]
  tac_simp []
  rfl

/-- The mirror's proof by case analysis of a list variable, each case by its related prover. -/
theorem byListSplit_eq (G : Internal.Globals) (n i : ℕ)
    (p₀' p₁' : List Tree → List Tree → Tree → Tree → Tree) (p₀ p₁ : Internal.Prover)
    (hp₀ : PRel p₀' p₀) (hp₁ : PRel p₁' p₁) :
    PRel («Tactics.byListSplit» (encGlobals G) (leaf n) (leaf i) p₀' p₁')
      (Tactics.byListSplit G n i p₀ p₁) := by
  have hL : ∀ Γ Φ t u, «Prover.byListIndWith» (encGlobals G) (leaf n) (leaf 0) (leaf 1)
      p₀' p₁' Γ (Φ.map encTerm) (encTerm t) (encTerm u) =
      encOpt ((Internal.byListIndWith G n 0 1 p₀ p₁ Γ Φ t u).map encConv) :=
    byListIndWith_eq G n 0 1 _ _ _ _ hp₀ hp₁
  intro Γ Φ t u
  simp only [«Tactics.byListSplit», template, Tactics.byListSplit]
  tac_simp []
  rcases Γ[i]? with _ | c
  · rfl
  tac_simp [hL, applyAbs_eq]
  rcases Internal.byListIndWith G n 0 1 p₀ p₁ (c :: Γ) (Φ.map Internal.weaken1) _ _ <;> rfl

/-- The mirror's proof by case analysis of a coproduct variable, each case by its related
prover. -/
theorem bySplit2_eq (kl kr i : ℕ) (p₀' p₁' : List Tree → List Tree → Tree → Tree → Tree)
    (p₀ p₁ : Internal.Prover) (hp₀ : PRel p₀' p₀) (hp₁ : PRel p₁' p₁) :
    PRel («Tactics.bySplit2» (leaf kl) (leaf kr) (leaf i) p₀' p₁')
      (Tactics.bySplit2 kl kr i p₀ p₁) := by
  have hp₀' : ∀ Γ Φ t u, p₀' Γ (Φ.map encTerm) (encTerm t) (encTerm u) =
      encOpt ((p₀ Γ Φ t u).map encConv) := hp₀
  have hp₁' : ∀ Γ Φ t u, p₁' Γ (Φ.map encTerm) (encTerm t) (encTerm u) =
      encOpt ((p₁ Γ Φ t u).map encConv) := hp₁
  intro Γ Φ t u
  simp only [«Tactics.bySplit2», template, Tactics.bySplit2]
  tac_simp []
  rcases Γ[i]? with _ | c
  · rfl
  tac_simp [coprodParts_eq]
  rcases Internal.coprodParts c with _ | ⟨a, b⟩
  · rfl
  tac_simp [p1_eq, p2_eq, mArr_eq, hp₀', hp₁', applyAbs_eq]
  rcases p₀ (a :: Γ) (Φ.map Internal.weaken1) _ _ with _ | q₀
  · rfl
  rcases p₁ (b :: Γ) (Φ.map Internal.weaken1) _ _ with _ | q₁ <;> rfl

/-- The mirror's proof by case analysis of the innermost list variable, each case by a related
prover. -/
theorem byListCases_eq (G : Internal.Globals) (n : ℕ)
    (p' : List Tree → List Tree → Tree → Tree → Tree) (p : Internal.Prover) (hp : PRel p' p) :
    PRel («Tactics.byListCases» (encGlobals G) (leaf n) p')
      (Tactics.byListCases G n p) :=
  byListIndWith_eq G n 0 1 _ _ _ _ hp hp

/-- The mirror's proof by induction on a bitstring, each case by its related prover. -/
theorem bitsInd_eq (G : Internal.Globals) (n : ℕ)
    (p₀' p₁' : List Tree → List Tree → Tree → Tree → Tree) (p₀ p₁ : Internal.Prover)
    (hp₀ : PRel p₀' p₀) (hp₁ : PRel p₁' p₁) :
    PRel («Tactics.bitsInd» (encGlobals G) (leaf n) p₀' p₁')
      (Tactics.bitsInd G n p₀ p₁) :=
  byListIndWith_eq G n 0 1 _ _ _ _ hp₀ (bySplit_eq 3 4 1 _ _ hp₁)

/-- The mirror's proof by case analysis of the innermost bitstring variable, each case by a
related prover. -/
theorem bitsCases_eq (G : Internal.Globals) (n : ℕ)
    (p' : List Tree → List Tree → Tree → Tree → Tree) (p : Internal.Prover) (hp : PRel p' p) :
    PRel («Tactics.bitsCases» (encGlobals G) (leaf n) p') (Tactics.bitsCases G n p) :=
  bitsInd_eq G n _ _ _ _ hp hp

/-- The mirror's proof by case analysis of a bitstring variable to a number of bits, each case by
a related prover. -/
theorem byBits_eq (G : Internal.Globals) (p' : List Tree → List Tree → Tree → Tree → Tree)
    (p : Internal.Prover) (hp : PRel p' p) (d i : ℕ) :
    PRel («Tactics.byBits» (encGlobals G) p' (leaf d) (leaf i))
      (Tactics.byBits G p d i) := by
  simp only [«Tactics.byBits», template, iter_leaf, Tactics.byBits]
  revert i
  exact Nat.rec (fun _ ↦ hp) (fun d ih i ↦ by
    rw [Nat.repeat]
    exact byListSplit_eq G 0 i _ _ _ _ hp (bySplit2_eq 3 4 1 _ _ _ _ (ih 1) (ih 1))) d

/-- The mirror's proof by case analysis of a list variable to three elements, at related
provers. -/
theorem byLength3_eq (G : Internal.Globals) (i : ℕ)
    (p' q' : List Tree → List Tree → Tree → Tree → Tree) (p q : Internal.Prover)
    (hp : PRel p' p) (hq : PRel q' q) :
    PRel («Tactics.byLength3» (encGlobals G) (leaf i) p' q')
      (Tactics.byLength3 G i p q) :=
  byListSplit_eq G 0 i _ _ _ _ hq (byListSplit_eq G 0 0 _ _ _ _ hq
    (byListSplit_eq G 0 0 _ _ _ _ hq (byListSplit_eq G 0 0 _ _ _ _ hp hq)))

/-! Proofs with hypotheses. -/

/-- The mirror's provers from rules and provers from rules are related when they are related
provers at related rules. -/
def KRel (k' : List Tree →
      List Tree → List Tree → Tree → Tree → Tree)
    (k : List NormRule → Internal.Prover) : Prop :=
  ∀ rs' rs, List.Forall₂ RRel rs' rs → PRel (k' rs') (k rs)

/-- The mirror's derivations from hypotheses and added rules and derivations from them are
related when they agree at every list of encoded hypotheses and related added rules. -/
def ARel (a' : List Tree → List Tree → Tree)
    (a : List Term → List NormRule → Option ConvDeriv) : Prop :=
  ∀ Φ₁ ex' ex, List.Forall₂ RRel ex' ex → a' (Φ₁.map encTerm) ex' = encOpt ((a Φ₁ ex).map encConv)

/-- The mirror's rule of the hypothesis of an index. -/
theorem hypRule_rel (i : ℕ) : RRel («Tactics.hypRule» (leaf i)) (.hyp i) := rfl

/-- A derivation with the cuts of a list of hypotheses and their derivations around it. -/
def wrapFrames (fs : List Tree) (rest : Tree) : Tree :=
  fs.foldr (fun f acc ↦ «Prover.dNode» (leaf 22) («Prelude.single» («Language.p1» f))
    («Theory.l2» («Language.p2» f) acc)) rest

/-- The hypotheses and rules the mirror cuts in from given hypotheses and rules and the derivations
from them are related: both fail, or the mirror's cuts around the prover's derivation at what it
collects, whose rules are related, are the derivation. -/
def WHRel (k : List NormRule → Internal.Prover) (Γ : List Tree) (t u : Term)
    (a' : List Tree → List Tree → Tree)
    (a : List Term → List NormRule → Option ConvDeriv) : Prop :=
  ∀ Φ₁ ex' ex, List.Forall₂ RRel ex' ex →
    (a' (Φ₁.map encTerm) ex' = encOpt none ∧ a Φ₁ ex = none) ∨
      ∃ (Φ₂ : List Term) (ex₂' : List Tree) (ex₂ : List NormRule) (fs : List Tree),
        a' (Φ₁.map encTerm) ex' = encOpt (some («Tactics.wh» («Derivation.terms» (Φ₂.map encTerm))
          («Tactics.rules» ex₂') («Tactics.frames» fs))) ∧
        List.Forall₂ RRel ex₂' ex₂ ∧
        (a Φ₁ ex).map encConv = ((k ex₂ Γ Φ₂ t u).map encConv).map (wrapFrames fs)

/-- The mirror's hypotheses cut in in normal form, with the rules that rewrite by them, and the
proof that gives them to a prover, at related rules. -/
theorem weakHyps_rel (G : Internal.Globals) (E : Array Internal.Entry) (n : ℕ)
    (rs' : List Tree) (rs : List NormRule) (hrs : List.Forall₂ RRel rs' rs) (is : List ℕ)
    (k : List NormRule → Internal.Prover) (m : Internal.Depth) (Γ : List Tree) (Φ : List Term)
    (t u : Term) :
    («Tactics.weakHyps» (encGlobals G) (E.toList.map encEntry) (leaf n) rs' (is.map leaf)
        (leaf (encDepth m)) Γ (Φ.map encTerm) = encOpt none ∧
      Tactics.withWeakHyps G E n rs is k m Γ Φ t u = none) ∨
    ∃ (Φ₂ : List Term) (ex₂' : List Tree) (ex₂ : List NormRule) (fs : List Tree),
      «Tactics.weakHyps» (encGlobals G) (E.toList.map encEntry) (leaf n) rs' (is.map leaf)
          (leaf (encDepth m)) Γ (Φ.map encTerm) =
        encOpt (some («Tactics.wh» («Derivation.terms» (Φ₂.map encTerm))
          («Tactics.rules» ex₂') («Tactics.frames» fs))) ∧
      List.Forall₂ RRel ex₂' ex₂ ∧
      (Tactics.withWeakHyps G E n rs is k m Γ Φ t u).map encConv =
        ((k ex₂ Γ Φ₂ t u).map encConv).map (wrapFrames fs) := by
  have hE : ∀ Γ Φ t, «Prover.eval» (encGlobals G) (E.toList.map encEntry) (leaf n) rs'
      (leaf 4096) (leaf (encDepth m)) Γ (Φ.map encTerm) (encTerm t) =
      encOpt ((Internal.evalC G E n rs 4096 m Γ Φ t).map encTCB) :=
    evalC_eq G E n rs' rs hrs 4096 m
  simp only [«Tactics.weakHyps», Tactics.withWeakHyps, foldr_eq]
  refine (?_ : WHRel k Γ t u _ _) Φ [] [] .nil
  refine List.rel_foldr (R := fun (i' : Tree) (i : ℕ) ↦ i' = leaf i)
    (fun i' i hi a' a ha ↦ ?_) (fun Φ₁ ex' ex hex ↦ .inr ⟨Φ₁, ex', ex, [], rfl, hex, ?_⟩)
    (List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun _ _ ↦ rfl))
  · subst hi
    intro Φ₁ ex' ex hex
    have hr := ha
    simp only [template]
    tac_simp [eqParts_eq]
    rcases Φ₁[i]? with _ | φ
    · exact .inl ⟨rfl, rfl⟩
    tac_simp [eqParts_eq]
    rcases Internal.eqParts φ with _ | ⟨a₀, b₀⟩
    · exact .inl ⟨rfl, rfl⟩
    tac_simp [p1_eq, p2_eq, hE]
    rcases Internal.evalC G E n rs 4096 m Γ Φ₁ a₀ with _ | ⟨a₁, da, _⟩
    · exact .inl ⟨rfl, rfl⟩
    tac_simp [hE]
    rcases Internal.evalC G E n rs 4096 m Γ Φ₁ b₀ with _ | ⟨b₁, db, _⟩
    · exact .inl ⟨rfl, rfl⟩
    have hr := ha (Φ₁ ++ [Term.eq a₁ b₁]) _ _
      (List.rel_append hex (.cons (hypRule_rel Φ₁.length) .nil))
    simp only [List.map_append, List.map_cons, List.map_nil] at hr
    tac_simp [appendNR_eq, append_eq]
    rcases hr with ⟨h1, h2⟩ | ⟨Φ₂, e₂', e₂, fs, h1, h3, h4⟩
    · left
      rw [h1, h2]
      exact ⟨rfl, rfl⟩
    · right
      rw [h1]
      refine ⟨Φ₂, e₂', e₂, «Language.pr» (encTerm (a₁.eq b₁)) (RoseTree.node 24
        [RoseTree.node 0 [encTerm (a₀.eq b₀)],
          RoseTree.node 2 [RoseTree.node 0 [], encConv da, encConv db],
          RoseTree.node 21 [RoseTree.node 0 [leaf i]]]) :: fs, ?_, h3, ?_⟩
      · mirror_simp [«Tactics.wh», «Tactics.frames», «Tactics.rules», label_some, child_some]
      · have h5 : ∀ o : Option ConvDeriv, (o.bind fun a ↦ some (RoseTree.node 22
            [RoseTree.node 0 [encTerm (a₁.eq b₁)], RoseTree.node 24
              [RoseTree.node 0 [encTerm (a₀.eq b₀)],
                RoseTree.node 2 [RoseTree.node 0 [], encConv da, encConv db],
                RoseTree.node 21 [RoseTree.node 0 [leaf i]]], encConv a])) =
            (o.map encConv).map fun r ↦ RoseTree.node 22
              [RoseTree.node 0 [encTerm (a₁.eq b₁)], RoseTree.node 24
                [RoseTree.node 0 [encTerm (a₀.eq b₀)],
                  RoseTree.node 2 [RoseTree.node 0 [], encConv da, encConv db],
                  RoseTree.node 21 [RoseTree.node 0 [leaf i]]], r] := fun o ↦ by
          cases o <;> rfl
        rw [h5, h4]
        simp only [Option.map_map, Function.comp_def]
        rfl
  · simp only [wrapFrames, List.foldr_nil, Option.map_map, Function.comp_def]

/-- The mirror's proof with hypotheses cut in in normal form and used as rewriting rules before
those given to a related prover from rules, at related rules. -/
theorem withWeakHyps_eq (G : Internal.Globals) (E : Array Internal.Entry) (n : ℕ)
    (rs' : List Tree) (rs : List NormRule)
    (hrs : List.Forall₂ RRel rs' rs) (is : List ℕ)
    (k' : List Tree →
      List Tree → List Tree → Tree → Tree → Tree)
    (k : List NormRule → Internal.Prover) (hk : KRel k' k) (m : Internal.Depth) :
    PRel («Tactics.withWeakHyps» (encGlobals G) (E.toList.map encEntry) (leaf n) rs'
        (is.map leaf) k' (leaf (encDepth m)))
      (Tactics.withWeakHyps G E n rs is k m) := by
  intro Γ Φ t u
  simp only [«Tactics.withWeakHyps»]
  rcases weakHyps_rel G E n rs' rs hrs is k m Γ Φ t u with ⟨h1, h2⟩ | ⟨Φ₂, e₂', e₂, fs, h1, h3, h4⟩
  · rw [h1, h2]
    rfl
  · have hk' := hk e₂' e₂ h3 Γ Φ₂ t u
    rw [h1, h4]
    mirror_simp [«Tactics.wh», «Tactics.frames», «Tactics.rules», «Prover.termsOf», hk',
      label_some, child_some, mapO_eq, foldr_eq, template]
    rfl

/-- The mirror's proof by induction on a list with the induction hypothesis in weak normal form
as a rewriting rule, at related rules. -/
theorem byListIndHypWeak_eq (G : Internal.Globals) (E : Array Internal.Entry) (n : ℕ)
    (rs' : List Tree) (rs : List NormRule)
    (hrs : List.Forall₂ RRel rs' rs) :
    PRel («Tactics.byListIndHypWeak» (encGlobals G) (E.toList.map encEntry) (leaf n)
        rs')
      (Tactics.byListIndHypWeak G E n rs) := by
  simp only [«Tactics.byListIndHypWeak», template, Tactics.byListIndHypWeak]
  refine byListIndWith_eq G n 0 1 _ _ _ _ (byWeak_eq G E n rs' rs hrs) fun Γ Φ t u ↦ ?_
  have h := withWeakHyps_eq G E n rs' rs hrs [Φ.length - 1] _ _
    (fun ex' ex hex ↦ byWeak_eq G E n _ _ (List.rel_append hex hrs)) .weak Γ Φ t u
  simp only [length_eq, List.length_map, sub_leaf, single_eq, appendNR_eq, List.map_cons,
    List.map_nil, encDepth] at h ⊢
  exact h

/-- The mirror's proof by induction on a bitstring with the induction hypothesis in normal form
as a rewriting rule, the construction's case by case analysis of its bit, at related rules. -/
theorem byBitsIndHyp_eq (G : Internal.Globals) (E : Array Internal.Entry)
    (rs' : List Tree) (rs : List NormRule)
    (hrs : List.Forall₂ RRel rs' rs) (m : Internal.Depth) :
    PRel («Tactics.byBitsIndHyp» (encGlobals G) (E.toList.map encEntry) rs'
        (leaf (encDepth m)))
      (Tactics.byBitsIndHyp G E rs m) := by
  simp only [«Tactics.byBitsIndHyp», template, Tactics.byBitsIndHyp]
  refine byListIndWith_eq G 0 0 1 _ _ _ _ (byMode_eq m G E 0 rs' rs hrs) <|
    bySplit_eq 3 4 1 _ _ fun Γ Φ t u ↦ ?_
  have h := withWeakHyps_eq G E 0 rs' rs hrs [Φ.length - 1] _ _
    (fun ex' ex hex ↦ byMode_eq m G E 0 _ _ (List.rel_append hex hrs)) m Γ Φ t u
  simp only [length_eq, List.length_map, sub_leaf, single_eq, appendNR_eq, List.map_cons,
    List.map_nil] at h ⊢
  exact h

/-- The mirror's rewriting of the function of an application to arguments by a hypothesis. -/
@[simp] theorem rwFun_eq (i k : ℕ) :
    «Tactics.rwFun» (leaf i) (leaf k) = encConv (Tactics.rwFun i k) := by
  simp only [«Tactics.rwFun», template, iter_leaf, Tactics.rwFun]
  exact Nat.rec (by tac_simp []; rfl) (fun k ih ↦ by
    rw [Nat.repeat, ih]
    tac_simp []) k

/-- The mirror's equations of the applications of two encoded functions to encoded lists of
arguments. -/
@[simp] theorem instEqs_eq (F H : Term) (αs : List (List Term)) :
    «Tactics.instEqs» (encTerm F) (encTerm H) (αs.map (·.map encTerm)) =
      (Tactics.instEqs F H αs).map encTerm := by
  simp only [«Tactics.instEqs», template, foldr_eq, Tactics.instEqs]
  exact αs.rec rfl fun α αs ih ↦ by
    simp only [List.map_cons, List.foldr_cons, ih, mApps_eq, mEq_eq]

/-- The instances' equations are as many as the lists of arguments. -/
@[simp] theorem length_instEqs (F H : Term) (αs : List (List Term)) :
    (Tactics.instEqs F H αs).length = αs.length :=
  List.length_map _

/-- The mirror's derivation under the equations of the instances, each cut in. -/
@[simp] theorem cutInsts_eq (F H : Term) (i : ℕ) (αs : List (List Term)) (rest : ConvDeriv) :
    «Tactics.cutInsts» (encTerm F) (encTerm H) (leaf i) (αs.map (·.map encTerm))
        (encConv rest) =
      encConv (Tactics.cutInsts F H i αs rest) := by
  simp only [«Tactics.cutInsts», template, foldr_eq, Tactics.cutInsts]
  exact αs.rec rfl fun α αs ih ↦ by
    simp only [List.map_cons, List.foldr_cons, ih]
    tac_simp [mApps_eq, rwFun_eq]

/-- The mirror's proof with the instances of a hypothesis equating functions, cut in and in normal
form as rewriting rules before those given to a related prover from rules, at related rules. -/
theorem withInsts_eq (G : Internal.Globals) (E : Array Internal.Entry) (n : ℕ)
    (rs' : List Tree) (rs : List NormRule)
    (hrs : List.Forall₂ RRel rs' rs) (h : ℕ) (αs : List (List Term))
    (k' : List Tree →
      List Tree → List Tree → Tree → Tree → Tree)
    (k : List NormRule → Internal.Prover) (hk : KRel k' k) (m : Internal.Depth) :
    PRel («Tactics.withInsts» (encGlobals G) (E.toList.map encEntry) (leaf n) rs'
        (leaf h) (αs.map (·.map encTerm)) k' (leaf (encDepth m)))
      (Tactics.withInsts G E n rs h αs k m) := by
  intro Γ Φ t u
  simp only [«Tactics.withInsts», template, Tactics.withInsts]
  tac_simp [eqParts_eq]
  rcases Φ[h]? with _ | φ
  · rfl
  tac_simp [eqParts_eq]
  rcases Internal.eqParts φ with _ | ⟨F, H⟩
  · rfl
  have hw := withWeakHyps_eq G E n rs' rs hrs ((List.range αs.length).map (Φ.length + ·)) k' k
    hk m Γ (Φ ++ Tactics.instEqs F H αs) t u
  simp only [List.map_append, List.map_map, Function.comp_def] at hw
  tac_simp [p1_eq, p2_eq, instEqs_eq, append_eq, range_eq, add_leaf, mapT_eq, List.map_map,
    length_instEqs, hw, cutInsts_eq]
  simp only [Option.map_eq_bind, Function.comp_def]

/-- The mirror's application of a definition of the translation's library, the arguments the
first first. -/
@[simp] theorem call_eq (k : ℕ) (θ : List Tree) (args : List Term) :
    «Translation.call» (leaf k) θ (args.map encTerm) =
      encTerm (Translation.call k θ args) := by
  simp only [«Translation.call», reverse_eq, ← List.map_reverse, mDefn_eq, Translation.call]

/-- The mirror's element of a list of formulas at a position. -/
@[simp] theorem nthOf_eq (X : Term) (p : ℕ) :
    «Tactics.nthOf» (encTerm X) (leaf p) = encTerm (Tactics.nthOf X p) := by
  have h : ∀ p : ℕ, Nat.repeat (fun Y ↦ «Translation.call» (leaf 7) [omega] [Y]) p
      (encTerm X) =
      encTerm (p.rec X fun _ Y ↦ Translation.call Translation.D.tail [omega] [Y]) :=
    Nat.rec rfl fun p ih ↦ by
      rw [Nat.repeat, ih]
      exact call_eq Translation.D.tail [omega] [_]
  simp only [«Tactics.nthOf», template, iter_leaf, single_eq, «Theory.l2», h,
    mStar_eq, mEq_eq, Tactics.nthOf, Theory.mirror_omega]
  exact call_eq Translation.D.headD [omega] [_, _]

/-- The mirror's derivations from hypotheses and indices of instances and derivations from them
are related when they agree at every list of encoded hypotheses and indices. -/
def IRel (a' : List Tree → List Tree → Tree) (a : List Term → List ℕ → Option ConvDeriv) : Prop :=
  ∀ Φ₁ is, a' (Φ₁.map encTerm) (is.map leaf) = encOpt ((a Φ₁ is).map encConv)

/-- The mirror's proof with the hypotheses at the children of an induction on rose trees and
their instances, at related rules, arguments and prover from indices of instances. -/
theorem withChildHyps_eq (G : Internal.Globals) (E : Array Internal.Entry) (n : ℕ)
    (rs' : List Tree) (rs : List NormRule)
    (hrs : List.Forall₂ RRel rs' rs) (h : ℕ) (kids : List ℕ)
    (args' : Tree → List (List Tree)) (args : ℕ → List (List Term))
    (hargs : ∀ p, args' (leaf p) = (args p).map (·.map encTerm))
    (k' : List Tree → List Tree → List Tree → Tree → Tree → Tree)
    (k : List ℕ → Internal.Prover) (hk : ∀ is, PRel (k' (is.map leaf)) (k is)) :
    PRel («Tactics.withChildHyps» (encGlobals G) (E.toList.map encEntry) (leaf n) rs'
        (leaf h) (kids.map leaf) args' k')
      (Tactics.withChildHyps G E n rs h kids args k) := by
  have hE : ∀ Γ Φ t, «Prover.eval» (encGlobals G) (E.toList.map encEntry) (leaf n)
      rs' (leaf 4096) (leaf 1) Γ (Φ.map encTerm) (encTerm t) =
      encOpt ((Internal.evalC G E n rs 4096 .weak Γ Φ t).map encTCB) :=
    evalC_eq G E n rs' rs hrs 4096 .weak
  have hEh : ∀ Γ Φ t, «Prover.eval» (encGlobals G) (E.toList.map encEntry) (leaf n)
      [«Tactics.hypRule» (leaf h)] (leaf 4096) (leaf 1) Γ (Φ.map encTerm) (encTerm t) =
      encOpt ((Internal.evalC G E n [.hyp h] 4096 .weak Γ Φ t).map encTCB) :=
    evalC_eq G E n _ _ (.cons (hypRule_rel h) .nil) 4096 .weak
  intro Γ Φ t u
  simp only [«Tactics.withChildHyps», template, Tactics.withChildHyps, foldr_eq]
  tac_simp [eqParts_eq]
  rcases Φ[h]? with _ | φ
  · rfl
  tac_simp [eqParts_eq]
  rcases Internal.eqParts φ with _ | ⟨L₀, R₀⟩
  · rfl
  tac_simp [p1_eq, p2_eq]
  refine (?_ : IRel _ _) Φ []
  refine List.rel_foldr (R := fun (p' : Tree) (p : ℕ) ↦ p' = leaf p)
    (fun p' p hp a' a ha ↦ ?_) (fun Φ₁ is ↦ hk is Γ Φ₁ t u)
    (List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun _ _ ↦ rfl))
  subst hp
  intro Φ₁ is
  tac_simp [nthOf_eq, hE, hEh]
  rcases Internal.evalC G E n rs 4096 .weak Γ Φ₁ (Tactics.nthOf L₀ p) with _ | ⟨A', dA, _⟩
  · rfl
  rcases Internal.evalC G E n rs 4096 .weak Γ Φ₁ (Tactics.nthOf R₀ p) with _ | ⟨B', dB, _⟩
  · rfl
  rcases Internal.evalC G E n [.hyp h] 4096 .weak Γ Φ₁ (Tactics.nthOf L₀ p) with _ | ⟨_, dAh, _⟩
  · rfl
  tac_simp [eqParts_eq]
  rcases Internal.eqParts A' with _ | ⟨F, H⟩
  · rfl
  have hr := ha (Φ₁ ++ [Term.eq A' B', A'] ++ Tactics.instEqs F H (args p))
    (is ++ (List.range (args p).length).map (Φ₁.length + 1 + 1 + ·))
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map,
    Function.comp_def] at hr
  tac_simp [p1_eq, p2_eq, hargs, instEqs_eq, append_eq, range_eq, add_leaf, mapT_eq,
    List.map_map, length_instEqs, hr, cutInsts_eq]
  simp only [Option.map_eq_bind, Function.comp_def]
  rfl

/-- The mirror's term with a variable moved to a new, innermost variable. -/
@[simp] theorem subVar_eq (i : ℕ) (x : Term) :
    «Tactics.subVar» (leaf i) (encTerm x) = encTerm (Tactics.subVar i x) := by
  simp only [«Tactics.subVar», template, weaken1_eq, Tactics.subVar]
  exact subst_eq _ _ (fun j ↦ if j = i + 1 then Term.var 0 else Term.var j) fun j ↦ by
    mirror_simp [beq_iff_eq]
    split <;> rfl

/-- The mirror's proof by case analysis of a list variable that a hypothesis mentions, the
hypothesis reverted, each case by its related prover. -/
theorem revertCase_eq (G : Internal.Globals) (n o lb i h : ℕ)
    (pNil' pCons' : List Tree → List Tree → Tree → Tree → Tree) (pNil pCons : Internal.Prover)
    (hN : PRel pNil' pNil) (hC : PRel pCons' pCons) :
    PRel («Tactics.revertCase» (encGlobals G) (leaf n) (leaf o) (leaf lb) (leaf i)
        (leaf h) pNil' pCons')
      (Tactics.revertCase G n o lb i h pNil pCons) := by
  have hN' : ∀ Γ Φ t u, pNil' Γ (Φ.map encTerm) (encTerm t) (encTerm u) =
      encOpt ((pNil Γ Φ t u).map encConv) := hN
  have hC' : ∀ Γ Φ t u, pCons' Γ (Φ.map encTerm) (encTerm t) (encTerm u) =
      encOpt ((pCons Γ Φ t u).map encConv) := hC
  intro Γ Φ t u
  simp only [«Tactics.revertCase», template, Tactics.revertCase]
  tac_simp [listPart_eq]
  rcases Γ[i]? with _ | c
  · rfl
  tac_simp [listPart_eq]
  rcases Internal.listPart c with _ | a
  · rfl
  tac_simp []
  rcases Φ[h]? with _ | ψ
  · rfl
  tac_simp [ttL_eq, impL_eq, subVar_eq, snocHyp_eq, lowerHyps_eq]
  rcases Internal.lowerHyps G n Γ (Φ.map Internal.weaken1 ++ [Internal.Logic.tt o]) with _ | Φ'
  · rfl
  tac_simp [instAt_eq, eqParts_eq]
  rcases Internal.eqParts ((Tactics.subVar i (t.eq u)).subst
    (Internal.instVar (Term.arr 0 [a] Term.star))) with _ | ⟨t₀, u₀⟩
  · rfl
  tac_simp [instAt_eq, p1_eq, p2_eq, snocHyp_eq, hN']
  rcases pNil Γ (Φ' ++ [(Tactics.subVar i ψ).subst (Internal.instVar (Term.arr 0 [a] Term.star))])
    t₀ u₀ with _ | d₀
  · rfl
  tac_simp [listConsAt_eq, eqParts_eq]
  rcases Internal.eqParts (Internal.listConsAt 1 a (Tactics.subVar i (t.eq u))) with _ | ⟨tc, uc⟩
  · rfl
  tac_simp [weakenElem_eq, snocHyp_eq, p1_eq, p2_eq, hC', impI_eq, trueI_eq, mLam_eq, add_leaf,
    instAt_eq, listConsAt_eq]
  simp only [Option.map_eq_bind, Function.comp_def]
  rfl

/-- A label's position is a definition's exactly at a definition. -/
theorem labelData_eq_defn (l : Internal.Label) : (labelData l).1 = 11 ↔ ∃ k θ, l = .defn k θ := by
  cases l <;> simp [labelData]

/-- The mirror's rule of β-reduction alone. -/
theorem betaRule_rel : List.Forall₂ RRel «Tactics.betaRule» [.rule .beta] :=
  .cons rfl .nil

/-- The mirror's proof of an equation of an implication and truth by the introduction of the
implication, at a related prover. -/
theorem byImpI_eq (G : Internal.Globals) (E : Array Internal.Entry) (o lb : ℕ)
    (p' : List Tree → List Tree → Tree → Tree → Tree) (p : Internal.Prover) (hp : PRel p' p) :
    PRel («Tactics.byImpI» (encGlobals G) (E.toList.map encEntry) (leaf o) (leaf lb) p')
      (Tactics.byImpI G E o lb p) := by
  have hp' : ∀ Γ Φ t u, p' Γ (Φ.map encTerm) (encTerm t) (encTerm u) =
      encOpt ((p Γ Φ t u).map encConv) := hp
  have hE : ∀ Γ Φ t, «Prover.eval» (encGlobals G) (E.toList.map encEntry) (leaf 0)
      «Tactics.betaRule» (leaf 4096) (leaf 0) Γ (Φ.map encTerm) (encTerm t) =
      encOpt ((Internal.evalC G E 0 [.rule .beta] 4096 .head Γ Φ t).map encTCB) :=
    evalC_eq G E 0 _ _ betaRule_rel 4096 .head
  intro Γ Φ t u
  simp only [Tactics.byImpI]
  rcases ht : Internal.evalC G E 0 [.rule .beta] 4096 .head Γ Φ t with _ | ⟨t', dt, _⟩
  · simp only [«Tactics.byImpI», template, hE, ht]
    rfl
  rcases hu : Internal.evalC G E 0 [.rule .beta] 4096 .head Γ Φ u with _ | ⟨u', du, _⟩
  · simp only [«Tactics.byImpI», template, hE, ht, hu]
    rfl
  obtain ⟨l, ts, rfl⟩ : ∃ l ts, t' = RoseTree.node l ts :=
    ⟨t'.label, t'.children, (RoseTree.node_label_children t').symm⟩
  obtain ⟨l', us, rfl⟩ : ∃ l us, u' = RoseTree.node l us :=
    ⟨u'.label, u'.children, (RoseTree.node_label_children u').symm⟩
  simp only [Option.bind_eq_bind, Option.bind_some, RoseTree.label_node, RoseTree.children_node]
  split
  · rename_i k θ q a k' θ'
    simp only [«Tactics.byImpI», template, hE, ht, hu]
    mirror_simp [p1_encTCB, p2_encTCB, mIs_eq, labelData, mD_eq, mArg_eq, beq_iff_eq,
      label_encTerm, RoseTree.label_node, Bool.and_eq_true]
    by_cases hk : k = o + 2 ∧ k' = o
    · have hp2 := hp' Γ (Φ ++ [Internal.Logic.tt o, a])
      simp only [List.map_append, List.map_cons, List.map_nil] at hp2
      simp only [hk, and_self, ↓reduceIte]
      tac_simp [eqParts_eq]
      rcases Internal.eqParts q with _ | ⟨l₀, r₀⟩
      · rfl
      tac_simp [p1_eq, p2_eq, ttL_eq, hp2, trueI_eq, impI_eq, Internal.Logic.cnd]
      simp only [Option.map_eq_bind, Function.comp_def]
    · simp only [hk, ↓reduceIte, Option.map_none]
      rfl
  · rename_i hne
    simp only [«Tactics.byImpI», template, hE, ht, hu]
    mirror_simp [p1_encTCB, mIs_eq, label_encTerm, RoseTree.label_node, Bool.and_eq_true,
      beq_iff_eq]
    split
    · rename_i hc
      obtain ⟨⟨h11, h2⟩, h11'⟩ := hc
      obtain ⟨k, θ, rfl⟩ := (labelData_eq_defn l).mp h11
      obtain ⟨k', θ', rfl⟩ := (labelData_eq_defn l').mp h11'
      match ts, h2 with
      | [q, a], _ => exact (hne k θ q a k' θ' rfl rfl rfl).elim
    · rfl

/-- The mirror's proof with the conclusions of implications among the hypotheses, cut in by
modus ponens and used as rewriting rules before those given to a related prover from rules. -/
theorem withImpElim_eq (o lb h : ℕ) (is : List ℕ)
    (k' : List Tree →
      List Tree → List Tree → Tree → Tree → Tree)
    (k : List NormRule → Internal.Prover) (hk : KRel k' k) :
    PRel («Tactics.withImpElim» (leaf o) (leaf lb) (leaf h) (is.map leaf) k')
      (Tactics.withImpElim o lb h is k) := by
  intro Γ Φ t u
  simp only [«Tactics.withImpElim», template, Tactics.withImpElim, foldr_eq]
  refine (?_ : ARel _ _) Φ [] [] .nil
  refine List.rel_foldr (R := fun (i' : Tree) (i : ℕ) ↦ i' = leaf i)
    (fun i' i hi a' a ha ↦ ?_) (fun Φ₁ ex' ex hex ↦ hk ex' ex hex Γ Φ₁ t u)
    (List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun _ _ ↦ rfl))
  subst hi
  intro Φ₁ ex' ex hex
  tac_simp [eqParts_eq]
  rcases Φ₁[i]? with _ | φ
  · rfl
  tac_simp [eqParts_eq]
  rcases Internal.eqParts φ with _ | ⟨L, R⟩
  · rfl
  obtain ⟨l, cs, rfl⟩ : ∃ l cs, L = RoseTree.node l cs :=
    ⟨L.label, L.children, (RoseTree.node_label_children L).symm⟩
  by_cases hc : (labelData l).1 = 11 ∧ cs.length = 2
  · obtain ⟨h11, h2⟩ := hc
    obtain ⟨k₀, θ, rfl⟩ := (labelData_eq_defn l).mp h11
    match cs, h2 with
    | [q, a], _ =>
      have hr := ha (Φ₁ ++ [q]) _ _ (List.rel_append hex (.cons (hypRule_rel Φ₁.length) .nil))
      simp only [List.map_append, List.map_cons, List.map_nil] at hr
      mirror_simp [p1_eq, p2_eq, mIs_eq, labelData, mD_eq, mArg_eq, beq_iff_eq, Bool.and_eq_true,
        RoseTree.label_node, RoseTree.children_node]
      by_cases hk : k₀ = o + 2
      · tac_simp [hk, appendNR_eq, append_eq, hr, trueI_eq, Internal.Logic.cnd, add_leaf,
          ↓reduceIte, Option.bind_assoc]
        simp only [Option.map_eq_bind, Function.comp_def]
        rfl
      · simp only [hk, ↓reduceIte]
        rfl
  · mirror_simp [p1_eq, p2_eq, mIs_eq, Bool.and_eq_true, beq_iff_eq, label_encTerm,
      RoseTree.label_node, RoseTree.children_node, hc]
    split
    · exact absurd ⟨rfl, rfl⟩ hc
    · rfl

/-- The mirror's index of a hypothesis rule's hypothesis, at a related rule. -/
theorem hypIndex_eq (r' : Tree) (r : NormRule)
    (hr : RRel r' r) :
    «Tactics.hypIndex» r' = encOpt ((Tactics.hypIndex r).map leaf) := by
  cases r with
  | thmAt j θ root m k =>
    obtain ⟨p, -, h1, -⟩ := hr
    simp only [«Tactics.hypIndex», template, h1]
    rfl
  | _ =>
    change r' = _ at hr
    simp only [«Tactics.hypIndex», template, hr]
    rfl

/-- The mirror's rewriting of an application's argument backward by a theorem. -/
theorem succPredRw_eq (j : ℕ) (l s : Term) :
    «Tactics.succPredRw» (leaf j) (encTerm l) (encTerm s) =
      encOpt ((Tactics.succPredRw j l s).map encTC) := by
  obtain ⟨lab, cs, rfl⟩ : ∃ l cs, s = RoseTree.node l cs :=
    ⟨s.label, s.children, (RoseTree.node_label_children s).symm⟩
  by_cases hc : (labelData lab).1 = 6 ∧ cs.length = 2
  · obtain rfl := (labelData_eq_app lab).mp hc.1
    match cs, hc.2 with
    | [f, x], _ =>
      have hI := instTerm_eq [] [Term.var 1, Term.var 0] l
      simp only [List.map_cons, List.map_nil] at hI
      simp only [«Tactics.succPredRw», template, Tactics.succPredRw]
      mirror_simp [mIs_eq, labelData, mArg_eq]
      tac_simp [hI]
      rfl
  · mirror_simp [«Tactics.succPredRw», mIs_eq, Bool.and_eq_true, beq_iff_eq,
      label_encTerm, RoseTree.label_node, RoseTree.children_node, hc]
    simp only [Tactics.succPredRw, RoseTree.label_node, RoseTree.children_node]
    split
    · exact absurd ⟨rfl, rfl⟩ hc
    · rfl

/-- The mirror's proof of an equation of two applications by rewriting their arguments backward
by a theorem, at a related prover. -/
theorem bySuccPred_eq (E : Array Internal.Entry) (j : ℕ)
    (p' : List Tree → List Tree → Tree → Tree → Tree) (p : Internal.Prover) (hp : PRel p' p) :
    PRel («Tactics.bySuccPred» (E.toList.map encEntry) (leaf j) p')
      (Tactics.bySuccPred E j p) := by
  have hp' : ∀ Γ Φ t u, p' Γ (Φ.map encTerm) (encTerm t) (encTerm u) =
      encOpt ((p Γ Φ t u).map encConv) := hp
  intro Γ Φ t u
  simp only [«Tactics.bySuccPred», template, Tactics.bySuccPred]
  tac_simp [Array.getElem?_toList, entryLanguage_eq]
  rcases E[j]? with _ | (b | s)
  · rfl
  · tac_simp [entryLanguage_eq, Internal.Entry.language?, thConcl_eq, eqParts_eq]
    rcases Internal.eqParts b.concl with _ | ⟨l, r⟩
    · rfl
    tac_simp [p1_eq, succPredRw_eq]
    rcases Tactics.succPredRw j l t with _ | ⟨t', dt⟩
    · rfl
    rcases Tactics.succPredRw j l u with _ | ⟨u', du⟩
    · rfl
    tac_simp [p1_encTC, p2_encTC, hp']
    simp only [Option.map_eq_bind, Function.comp_def]
  · rfl

/-! Proof search. -/

/-- The mirror's list of lists without its head. -/
@[simp] theorem tailTss_eq (xs : List (List Tree)) : «Tactics.tailTss» xs = xs.tail := by
  cases xs <;> rfl

/-- The mirror's concatenation of a list of lists. -/
@[simp] theorem concatTss_eq (xs : List (List Tree)) :
    «Tactics.concatTss» xs = xs.flatten := by
  simp only [«Tactics.concatTss», template, foldr_eq]
  exact xs.rec rfl fun x xs ih ↦ by rw [List.foldr_cons, ih, append_eq, List.flatten_cons]

/-- The mirror's subterms of an encoded term outside binders and folds' starts and steps. -/
theorem openSubterms_eq (t : Term) :
    «Tactics.openSubterms» (encTerm t) = (Tactics.openSubterms t).map encTerm := by
  simp only [«Tactics.openSubterms», template, Tactics.openSubterms]
  refine para_enc _ _ (fun (v : List Tree) (w : List Term) ↦ v = w.map encTerm)
    «Tactics.subtermsStep» _ (fun l v xs hx ↦ ?_) t
  have hc : ∀ k, ((xs.map fun x ↦ x.2.1).drop k).flatten =
      (((xs.map fun x ↦ (x.1, x.2.2)).drop k).flatMap (·.2)).map encTerm := fun k ↦ by
    rw [← List.map_drop, ← List.map_drop, List.flatMap_map, List.map_flatMap]
    simp only [List.flatten_eq_flatMap, List.flatMap_map]
    exact List.flatMap_congr fun x hx' ↦ hx x (List.mem_of_mem_drop hx')
  have hr : ∀ k : ℕ, Nat.repeat «Tactics.tailTss» (k + 1)
      (v :: xs.map fun x ↦ x.2.1) = (xs.map fun x ↦ x.2.1).drop k :=
    Nat.rec rfl fun k ih ↦ by rw [Nat.repeat, ih, tailTss_eq, List.tail_drop]
  have h0 := hc 0
  simp only [List.drop_zero] at h0
  change «Tactics.subtermsStep» (encTerm (RoseTree.node l (xs.map Prod.fst))) _ = _
  have h2 : Nat.repeat «Tactics.tailTss» 2 (v :: xs.map fun x ↦ x.2.1) =
      (xs.map fun x ↦ x.2.1).drop 1 := hr 1
  have h3 : Nat.repeat «Tactics.tailTss» 3 (v :: xs.map fun x ↦ x.2.1) =
      (xs.map fun x ↦ x.2.1).drop 2 := hr 2
  simp only [«Tactics.subtermsStep», template]
  cases l <;> mirror_simp [labelData, label_encTerm, RoseTree.label_node, tailTss_eq,
    concatTss_eq, iter_leaf]
  all_goals first
    | rw [h3, hc 2]
    | rw [h2, hc 1]
    | rw [h0]

/-- The mirror's first image of an element of a list that is present, at a related function. -/
theorem findSomeT_eq {α β : Type} (e : α → Tree) (g : β → Tree) (f' : Tree → Tree)
    (f : α → Option β) (hf : ∀ x, f' (e x) = encOpt ((f x).map g)) (xs : List α) :
    «Tactics.findSomeT» f' (xs.map e) = encOpt ((xs.findSome? f).map g) := by
  simp only [«Tactics.findSomeT», template, foldr_eq]
  exact xs.rec rfl fun x xs ih ↦ by
    simp only [List.map_cons, List.foldr_cons, ih, hf, List.findSome?_cons]
    cases f x <;> rfl

/-- The mirror's test that an encoded term mentions a variable. -/
@[simp] theorem mentions_eq (t : Term) (i : ℕ) :
    «Tactics.mentions» (encTerm t) (leaf i) = ofBool (Tactics.mentions t i) := by
  simp only [«Tactics.mentions», template, uses_eq, lt_leaf, Tactics.mentions]

/-- A predicate on variables' indices and the mirror's are related when they agree at every
index. -/
def SkipRel (skip' : Tree → Tree) (skip : ℕ → Bool) : Prop := ∀ i, skip' (leaf i) = ofBool (skip i)

/-- The mirror's index of an encoded term that is a variable a predicate does not hold of. -/
theorem varUnless_eq (skip' : Tree → Tree) (skip : ℕ → Bool) (hs : SkipRel skip' skip)
    (m : Term) :
    «Tactics.varUnless» skip' (encTerm m) =
      encOpt ((Tactics.varUnless skip m).map leaf) := by
  obtain ⟨l, cs, rfl⟩ : ∃ l cs, m = RoseTree.node l cs :=
    ⟨m.label, m.children, (RoseTree.node_label_children m).symm⟩
  cases l <;> mirror_simp [«Tactics.varUnless», Tactics.varUnless, labelData,
    label_encTerm, mD_eq, none_eq]
  rename_i i
  rw [hs i]
  cases skip i <;> rfl

/-- The mirror's variable an encoded case analysis is stuck on. -/
theorem scrutVar_eq (skip' : Tree → Tree) (skip : ℕ → Bool) (hs : SkipRel skip' skip) (u : Term) :
    «Tactics.scrutVar» skip' (encTerm u) =
      encOpt ((Tactics.scrutVar skip u).map leaf) := by
  obtain ⟨l, cs, rfl⟩ : ∃ l cs, u = RoseTree.node l cs :=
    ⟨u.label, u.children, (RoseTree.node_label_children u).symm⟩
  cases l <;> rcases cs with _ | ⟨f, _ | ⟨m, _ | ⟨e, cs⟩⟩⟩ <;>
    mirror_simp [«Tactics.scrutVar», Tactics.scrutVar, labelData, mIs_eq, none_eq,
      beq_iff_eq, Nat.reduceEqDiff]
  obtain ⟨lf, fcs, rfl⟩ : ∃ l cs, f = RoseTree.node l cs :=
    ⟨f.label, f.children, (RoseTree.node_label_children f).symm⟩
  cases lf <;> mirror_simp [labelData, label_encTerm, mD_eq, mArg_eq, none_eq]
  rename_i k θ
  by_cases hk : k = 5
  · subst hk
    mirror_simp [varUnless_eq skip' skip hs]
  · simp only [hk, beq_iff_eq, ↓reduceIte]
    split
    · rename_i h
      exact absurd (Internal.Label.arr.inj h).1 hk
    · rfl

/-- The mirror's variable an encoded fold is stuck on. -/
theorem datumVar_eq (skip' : Tree → Tree) (skip : ℕ → Bool) (hs : SkipRel skip' skip) (u : Term) :
    «Tactics.datumVar» skip' (encTerm u) =
      encOpt ((Tactics.datumVar skip u).map leaf) := by
  obtain ⟨l, cs, rfl⟩ : ∃ l cs, u = RoseTree.node l cs :=
    ⟨u.label, u.children, (RoseTree.node_label_children u).symm⟩
  cases l <;> rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, cs⟩⟩⟩⟩ <;>
    mirror_simp [«Tactics.datumVar», Tactics.datumVar, labelData, mIs_eq, none_eq,
      beq_iff_eq, Nat.reduceEqDiff, mArg_eq, varUnless_eq skip' skip hs]

/-- The mirror's type, test and branches of an encoded conditional of the library. -/
theorem condParts_eq (w : Term) :
    «Tactics.condParts» (encTerm w) = encOpt ((Tactics.condParts w).map encCond) := by
  obtain ⟨l, cs, rfl⟩ : ∃ l cs, w = RoseTree.node l cs :=
    ⟨w.label, w.children, (RoseTree.node_label_children w).symm⟩
  cases l <;> rcases cs with _ | ⟨d, _ | ⟨y, _ | ⟨c, _ | ⟨e, cs⟩⟩⟩⟩ <;>
    mirror_simp [«Tactics.condParts», Tactics.condParts, labelData, mIs_eq, none_eq,
      beq_iff_eq, Nat.reduceEqDiff]
  · rename_i k θ
    rcases θ with _ | ⟨a, _ | ⟨b, θ⟩⟩ <;>
      mirror_simp [mD_eq, mArg_eq, labelData, beq_iff_eq, Nat.reduceEqDiff, some_eq, none_eq,
        «Theory.l4»]
    · by_cases hk : k = 6
      · simp only [hk, ↓reduceIte, Translation.D.cond, Option.map_some, encCond]
        rfl
      · simp only [hk, ↓reduceIte, Translation.D.cond, Option.map_none]
    · split
      · rename_i h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        omega
      · rfl
  · split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      omega
    · rfl

/-- The mirror's variable an encoded folded conditional is stuck on. -/
theorem condVar_eq (skip' : Tree → Tree) (skip : ℕ → Bool) (hs : SkipRel skip' skip) (u : Term) :
    «Tactics.condVar» skip' (encTerm u) = encOpt ((Tactics.condVar skip u).map leaf) := by
  simp only [«Tactics.condVar», template, Tactics.condVar, condParts_eq, bindO_eq]
  rcases Tactics.condParts u with _ | ⟨a, c, y, d⟩
  · rfl
  · simp only [Option.map_some, Option.elim_some, encCond, children_eq, RoseTree.children_node]
    mirror_simp [varUnless_eq skip' skip hs]

/-- The mirror's variable an encoded weak normal form is stuck on. -/
theorem stuckVar_eq (skip' : Tree → Tree) (skip : ℕ → Bool) (hs : SkipRel skip' skip) (t : Term) :
    «Tactics.stuckVar» skip' (encTerm t) =
      encOpt ((Tactics.stuckVar skip t).map leaf) := by
  simp only [«Tactics.stuckVar», template, Tactics.stuckVar, openSubterms_eq,
    findSomeT_eq encTerm leaf _ _ (scrutVar_eq skip' skip hs),
    findSomeT_eq encTerm leaf _ _ (datumVar_eq skip' skip hs), isSome_eq]
  cases (Tactics.openSubterms t).findSome? (Tactics.scrutVar skip) <;> rfl

/-- The mirror's variable an encoded weak normal form is stuck on, a folded conditional's test
among them. -/
theorem stuckVarC_eq (skip' : Tree → Tree) (skip : ℕ → Bool) (hs : SkipRel skip' skip)
    (t : Term) :
    «Tactics.stuckVarC» skip' (encTerm t) =
      encOpt ((Tactics.stuckVarC skip t).map leaf) := by
  simp only [«Tactics.stuckVarC», template, Tactics.stuckVarC, «Tactics.orO»,
    openSubterms_eq, findSomeT_eq encTerm leaf _ _ (condVar_eq skip' skip hs),
    stuckVar_eq skip' skip hs, isSome_eq]
  cases (Tactics.openSubterms t).findSome? (Tactics.condVar skip) <;> rfl

/-- The mirror's conjunction with a true first conjunct. -/
@[simp] theorem and_true_left (x : Tree) : «Prelude.and» (ofBool true) x = x := rfl

/-- The mirror's test of an encoded term's being an application of a definition to two
arguments. -/
theorem isApps2_eq (k : ℕ) (u : Term) :
    «Tactics.isApps2» (leaf k) (encTerm u) = ofBool (Tactics.isApps2 k u) := by
  obtain ⟨l, cs, rfl⟩ : ∃ l cs, u = RoseTree.node l cs :=
    ⟨u.label, u.children, (RoseTree.node_label_children u).symm⟩
  cases l <;> rcases cs with _ | ⟨f, _ | ⟨x, _ | ⟨e, cs⟩⟩⟩ <;>
    mirror_simp [«Tactics.isApps2», Tactics.isApps2, labelData, mIs_eq,
      beq_iff_eq, Nat.reduceEqDiff, and_false_left, and_true_left]
  · obtain ⟨lf, fcs, rfl⟩ : ∃ l cs, f = RoseTree.node l cs :=
      ⟨f.label, f.children, (RoseTree.node_label_children f).symm⟩
    cases lf <;> rcases fcs with _ | ⟨g, _ | ⟨y, _ | ⟨e, fcs⟩⟩⟩ <;>
      mirror_simp [labelData, mIs_eq, mArg_eq, beq_iff_eq, Nat.reduceEqDiff, and_false_left,
        and_true_left]
    · obtain ⟨lg, gcs, rfl⟩ : ∃ l cs, g = RoseTree.node l cs :=
        ⟨g.label, g.children, (RoseTree.node_label_children g).symm⟩
      cases lg <;> mirror_simp [labelData, label_encTerm, mD_eq, beq_iff_eq, and_false_left,
        and_true_left]
      all_goals first
        | rfl
        | (rename_i k' θ
           rcases θ with _ | ⟨a, θ⟩
           · by_cases h : k' = k
             · subst h
               simp
             · simp [h, beq_false_of_ne h]
           · have hn : decide (RoseTree.node 0 (a :: θ) = RoseTree.node 0 ([] : List Tree)) =
                 false := decide_eq_false fun h ↦ by cases h
             simp [hn])
    · rw [beq_false_of_ne (by omega), and_false_left]
  · rw [beq_false_of_ne (by omega), and_false_left]

/-- The mirror's applications of a definition to two arguments among an encoded term's
subterms. -/
theorem appsOf_eq (k : ℕ) (t : Term) :
    «Tactics.appsOf» (leaf k) (encTerm t) = (Tactics.appsOf k t).map encTerm := by
  simp only [«Tactics.appsOf», template, Tactics.appsOf, openSubterms_eq, foldr_eq]
  exact (Tactics.openSubterms t).rec rfl fun u us ih ↦ by
    simp only [List.map_cons, List.foldr_cons, ih, isApps2_eq, List.filter_cons]
    cases Tactics.isApps2 k u <;> rfl

/-- The removal of duplicates from a list's image under a map, after an accumulator's image,
under a comparison the map preserves. -/
theorem eraseDupsBy_loop_map {α β : Type} (f : α → β) (r : α → α → Bool) (r' : β → β → Bool)
    (hf : ∀ a b, r' (f a) (f b) = r a b) :
    ∀ as bs : List α, List.eraseDupsBy.loop r' (as.map f) (bs.map f) =
      (List.eraseDupsBy.loop r as bs).map f :=
  List.rec (fun bs ↦ by simp only [List.map_nil, List.eraseDupsBy.loop, List.map_reverse])
    fun a as ih bs ↦ by
      have ha : (bs.map f).any (r' (f a)) = bs.any (r a) := by
        simp only [List.any_map, Function.comp_def, hf]
      simp only [List.map_cons, List.eraseDupsBy.loop, ha]
      cases bs.any (r a)
      · exact ih (a :: bs)
      · exact ih bs

/-- The mirror's reversal of an accumulator onto a list by a continuation fold. -/
theorem revOnto_eq (acc : List (List Tree)) : ∀ a : List (List Tree),
    Const.foldr (fun (x : List Tree) (k : List (List Tree) → List (List Tree)) b ↦ k (x :: b))
      (fun b ↦ b) acc a = acc.reverse ++ a :=
  acc.rec (fun _ ↦ rfl) fun x xs ih a ↦ by
    simp only [foldr_eq, List.foldr_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append] at ih ⊢
    exact ih (x :: a)

/-- The mirror's removal of duplicates from a list of lists, the first occurrences kept. -/
theorem eraseDupsTss_loop (xss : List (List Tree)) :
    «Tactics.eraseDupsTss» xss =
      List.eraseDupsBy.loop (fun a b ↦ decide (b = a)) xss [] := by
  have hany (x : List Tree) (acc : List (List Tree)) :
      List.foldr (fun (y : List Tree) (b : Tree) ↦ «Prelude.or»
        («Base.equalTs» y x) b) (leaf 0) acc =
        ofBool (acc.any fun y ↦ decide (y = x)) :=
    acc.rec rfl fun y ys ih ↦ by
      rw [List.foldr_cons, ih, equalTs_eq, or_eq, List.any_cons]
  have h : ∀ acc, Const.foldr (fun (x : List Tree) (k : List (List Tree) → List (List Tree))
      (acc : List (List Tree)) ↦ if (Const.foldr (fun (y : List Tree) (b : Tree) ↦
        «Prelude.or» («Base.equalTs» y x) b) (leaf 0) acc).label ≠ 0
        then k acc else k (x :: acc))
      (fun acc ↦ Const.foldr (fun (x : List Tree) (k : List (List Tree) → List (List Tree)) b ↦
        k (x :: b)) (fun b ↦ b) acc []) xss acc =
      List.eraseDupsBy.loop (fun a b ↦ decide (b = a)) xss acc :=
    xss.rec (fun acc ↦ by simp [List.eraseDupsBy.loop, revOnto_eq]) fun x xs ih acc ↦ by
      simp only [foldr_eq, List.foldr_cons, hany, List.eraseDupsBy.loop] at ih ⊢
      cases acc.any fun y ↦ decide (y = x)
      · exact ih (x :: acc)
      · exact ih acc
  exact h []

/-- The mirror's removal of duplicates from encoded lists of terms. -/
theorem eraseDupsTss_eq (xss : List (List Term)) :
    «Tactics.eraseDupsTss» (xss.map (·.map encTerm)) =
      xss.eraseDups.map (·.map encTerm) := by
  rw [eraseDupsTss_loop, List.eraseDups, List.eraseDupsBy,
    ← eraseDupsBy_loop_map (·.map encTerm) (· == ·) _ ?_ xss []]
  · rfl
  · intro a b
    simp only [List.map_inj_right encTerm_inj, eq_comm]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, decide_eq_true_eq])

/-- The mirror's arguments at which a matching related to a matching of {lit}`k` variables
matches an encoded term's subterms. -/
theorem matchesWith_eq (m' : Tree → Tree → List Tree → Tree)
    (m : ℕ → Term → List (Option Term) → Option (List (Option Term))) (hm : MRel m' m) (k : ℕ)
    (t : Term) :
    «Tactics.matchesWith» m' (leaf k) (encTerm t) =
      (Tactics.matchesWith m k t).map (·.map encTerm) := by
  simp only [«Tactics.matchesWith», template, Tactics.matchesWith, openSubterms_eq, foldr_eq]
  generalize hσ : (List.range (k + 64)).map (fun j ↦
    if j < k then none else some (Translation.v (j - k))) = σ₀
  have hs : «Base.mapT» (fun j ↦ if (Const.lt j (leaf k)).label ≠ 0 then
      «Prelude.none» else «Prelude.some»
        («Language.var» (Const.sub j (leaf k))))
      («Base.range» (Const.add (leaf k) (leaf 64))) = σ₀.map encOT := by
    rw [← hσ]
    simp only [add_leaf, range_eq, mapT_eq, List.map_map]
    refine List.map_congr_left fun j _ ↦ ?_
    by_cases h : j < k <;> simp [h, lt_leaf, sub_leaf, mVar_eq, encOT, none_eq, some_eq]
  have hr (u : Term) : «Base.bindO» (m' (leaf 0) (encTerm u) (σ₀.map encOT))
      (fun s ↦ «Base.allSomeT» («Base.take» (leaf k)
        (Const.children s))) =
      encOpt (((m 0 u σ₀).bind fun σ ↦ (σ.take k).mapM id).map
        fun σ ↦ RoseTree.node 0 (σ.map encTerm)) := by
    rw [hm 0 u σ₀]
    rcases m 0 u σ₀ with _ | σ
    · rfl
    · have hc : Const.children (encSigma σ) = σ.map fun o ↦ encOpt (o.map encTerm) := by
        simp [encSigma, encOT]
      simp only [Option.map_some, bindO_eq, Option.elim_some, hc, take_eq, ← List.map_take,
        allSomeT_eq, Infer.mapM_map_option (fun o : Option Term ↦ o) encTerm,
        Option.bind_some, Option.map_map]
      rfl
  rw [hs, ← eraseDupsTss_eq]
  refine congrArg _ ?_
  exact (Tactics.openSubterms t).rec rfl fun u us ih ↦ by
    simp only [List.map_cons, List.foldr_cons, hr, ih, List.filterMap_cons, isSome_eq]
    rcases m 0 u σ₀ with _ | σ
    · simp
    · cases h : List.mapM (m := Option) id (List.take k σ) <;> simp [h]

/-- The mirror's arguments at which the body of an abstraction of {lit}`k` variables matches an
encoded term's subterms. -/
theorem matchesOf_eq (body : Term) (k : ℕ) (t : Term) :
    «Tactics.matchesOf» (encTerm body) (leaf k) (encTerm t) =
      (Tactics.matchesOf body k t).map (·.map encTerm) :=
  matchesWith_eq _ _ (matchTerm_eq body) k t

/-- The mirror's appending of lists of lists. -/
@[simp] theorem appendTss_eq (xs ys : List (List Tree)) :
    «Tactics.appendTss» xs ys = xs ++ ys := by
  simp only [«Tactics.appendTss», template, foldr_eq]
  exact xs.rec rfl fun x xs ih ↦ by rw [List.foldr_cons, ih, List.cons_append]

/-- The mirror's arguments at which the body of a hypothesis's abstraction of one variable, in
normal form to a depth, matches the subterms of encoded terms, at related rules. -/
theorem instArgs_eq (m : Internal.Depth) (G : Internal.Globals) (E : Array Internal.Entry)
    (n : ℕ) (rs' : List Tree) (rs : List NormRule)
    (hrs : List.Forall₂ RRel rs' rs) (Γ : List Tree) (Φ : List Term) (t' u' : Term) (h : ℕ) :
    «Tactics.instArgs» (leaf (encDepth m)) (encGlobals G) (E.toList.map encEntry)
        (leaf n) rs' Γ (Φ.map encTerm) (encTerm t') (encTerm u') (leaf h) =
      (Tactics.instArgs m G E n rs Γ Φ t' u' h).map (·.map encTerm) := by
  simp only [«Tactics.instArgs», template, Tactics.instArgs]
  tac_simp [eqParts_eq]
  rcases Φ[h]? with _ | φ
  · rfl
  tac_simp [eqParts_eq]
  rcases Internal.eqParts φ with _ | ⟨F, H⟩
  · rfl
  obtain ⟨l, cs, rfl⟩ : ∃ l cs, F = RoseTree.node l cs :=
    ⟨F.label, F.children, (RoseTree.node_label_children F).symm⟩
  by_cases hlam : (labelData l).1 = 5 ∧ cs.length = 1
  · obtain ⟨hl, h1⟩ := hlam
    obtain ⟨a, rfl⟩ := (labelData_eq_lam l).mp hl
    match cs, h1 with
    | [b], _ =>
      have he := evalC_eq G E n rs' rs hrs 4096 m (a :: Γ) (Φ.map Internal.weaken1) b
      simp only [List.map_map, Function.comp_def] at he
      mirror_simp [p1_eq, mIs_eq, labelData, mArg_eq, mD_eq, mapT_weaken1, he]
      rcases Internal.evalC G E n rs 4096 m (a :: Γ) (Φ.map Internal.weaken1) b with _ | ⟨bw, _⟩
      · rfl
      · simp only [Option.map_some, Option.isSome_some, Option.getD_some, p1_encTCB,
          matchesOf_eq, ite_true, appendTss_eq, ← List.map_append, eraseDupsTss_eq]
  · have hf : ((labelData l).1 == 5 && cs.length == 1) = false :=
      Bool.eq_false_iff.mpr fun h ↦ hlam (by simpa only [Bool.and_eq_true, beq_iff_eq] using h)
    mirror_simp [p1_eq, mIs_eq, hf]
    split
    · exact absurd ⟨rfl, rfl⟩ hlam
    · rfl

/-- The mirror's indices with the nonempty lists of arguments found at them. -/
theorem foldr_found (A' : Tree → List (List Tree)) (A : ℕ → List (List Term))
    (hA : ∀ h, A' (leaf h) = (A h).map (·.map encTerm)) (hs : List ℕ) :
    Const.foldr (fun x acc ↦ Const.lcase (A' x) acc fun _ _ ↦ (x, A' x) :: acc) []
        (hs.map leaf) =
      (hs.filterMap fun h ↦ if (A h).isEmpty then none else some (h, A h)).map
        fun p ↦ (leaf p.1, p.2.map (·.map encTerm)) := by
  simp only [foldr_eq, List.foldr_map]
  exact hs.rec rfl fun h hs ih ↦ by
    rw [List.foldr_cons, ih, hA, List.filterMap_cons]
    cases A h <;> rfl

/-- The mirror's continuation fold of proofs with instances found at hypotheses, each cut in
before the rules added so far, at related rules and a related prover from rules to finish. -/
theorem foldr_withInsts_rel (G : Internal.Globals) (E : Array Internal.Entry) (n : ℕ)
    (rs' : List Tree) (rs : List NormRule)
    (hrs : List.Forall₂ RRel rs' rs) (m : Internal.Depth)
    (next' : List Tree →
      List Tree → List Tree → Tree → Tree → Tree)
    (next : List NormRule → Internal.Prover) (hn : KRel next' next)
    (found : List (ℕ × List (List Term))) :
    KRel (Const.foldr (fun (ha : Tree × List (List Tree))
        (k : List Tree →
          List Tree → List Tree → Tree → Tree → Tree) extra ↦
        «Tactics.withInsts» (encGlobals G) (E.toList.map encEntry) (leaf n) rs' ha.1
          ha.2 (fun ex ↦ k («Tactics.appendNR» extra ex)) (leaf (encDepth m)))
        next' (found.map fun p ↦ (leaf p.1, p.2.map (·.map encTerm))))
      (found.foldr (fun (p : ℕ × List (List Term)) (k : List NormRule → Internal.Prover) extra ↦
        Tactics.withInsts G E n rs p.1 p.2 (fun ex ↦ k (extra ++ ex)) m) next) := by
  simp only [foldr_eq, List.foldr_map]
  exact found.rec hn fun p found ih ex' ex hex ↦
    withInsts_eq G E n rs' rs hrs p.1 p.2 _ _
      (fun a' a ha ↦ by rw [appendNR_eq]; exact ih _ _ (List.rel_append hex ha)) m

/-- The mirror's proof of an equation by weak reduction with the instances of the hypotheses
below a number at the arguments at which their abstractions' bodies match the sides' normal forms
to a depth, cut in before the rules given to a related prover from rules, at related rules. -/
theorem byInstsOnce_eq (m : Internal.Depth) (G : Internal.Globals) (E : Array Internal.Entry)
    (n : ℕ) (rs' : List Tree) (rs : List NormRule)
    (hrs : List.Forall₂ RRel rs' rs) (hs : ℕ)
    (next' : List Tree →
      List Tree → List Tree → Tree → Tree → Tree)
    (next : List NormRule → Internal.Prover) (hn : KRel next' next) :
    PRel («Tactics.byInstsOnce» (leaf (encDepth m)) (encGlobals G)
        (E.toList.map encEntry) (leaf n) rs' (leaf hs) next')
      (Tactics.byInstsOnce m G E n rs hs next) := by
  have hE : ∀ Γ Φ t, «Prover.eval» (encGlobals G) (E.toList.map encEntry) (leaf n) rs'
      (leaf 4096) (leaf (encDepth m)) Γ (Φ.map encTerm) (encTerm t) =
      encOpt ((Internal.evalC G E n rs 4096 m Γ Φ t).map encTCB) :=
    evalC_eq G E n rs' rs hrs 4096 m
  intro Γ Φ t u
  simp only [«Tactics.byInstsOnce», template, Tactics.byInstsOnce, hE]
  rcases Internal.evalC G E n rs 4096 m Γ Φ t with _ | ⟨t', dt, _⟩
  · rfl
  tac_simp [hE]
  rcases Internal.evalC G E n rs 4096 m Γ Φ u with _ | ⟨u', du, _⟩
  · rfl
  have hmin : (if (Const.lt (leaf hs) (leaf Φ.length)).label ≠ 0 then leaf hs
      else leaf Φ.length) = leaf (min hs Φ.length) := by
    rw [lt_leaf]
    by_cases h : hs < Φ.length
    · rw [decide_eq_true h]
      exact (ite_eq_left (by decide)).trans (congrArg leaf (Nat.min_eq_left (by omega)).symm)
    · rw [decide_eq_false h]
      exact (ite_eq_right (by decide)).trans (congrArg leaf (Nat.min_eq_right (by omega)).symm)
  tac_simp [p1_encTCB, equal_eq, encTerm_eq_iff, hmin, range_eq,
    foldr_found _ _ (instArgs_eq m G E n rs' rs hrs Γ Φ t' u')]
  by_cases htu : t' = u'
  · simp only [htu, decide_true, ofBool_true, label_leaf, ne_eq, one_ne_zero, not_false_eq_true,
      ↓reduceIte]
    exact byMode_eq m G E n rs' rs hrs Γ Φ t u
  simp only [htu, decide_false, ofBool_false, label_leaf, ne_eq, not_true_eq_false, ↓reduceIte]
  generalize (List.range (min hs Φ.length)).filterMap (fun h ↦
    if (Tactics.instArgs m G E n rs Γ Φ t' u' h).isEmpty = true then none
    else some (h, Tactics.instArgs m G E n rs Γ Φ t' u' h)) = found
  rcases found with _ | ⟨p, found⟩
  · rfl
  exact foldr_withInsts_rel G E n rs' rs hrs m next' next hn (p :: found) [] [] .nil Γ Φ t u

/-- The mirror's first present one of two optional trees. -/
@[simp] theorem orO_eq {α : Type} (f : α → Tree) (o o' : Option α) :
    «Tactics.orO» (encOpt (o.map f)) (encOpt (o'.map f)) =
      encOpt ((o.orElse fun _ ↦ o').map f) := by
  cases o <;> rfl

/-- The mirror's proofs, after rules added, by reduction at related rules. -/
theorem instsLast_rel (m : Internal.Depth) (G : Internal.Globals) (E : Array Internal.Entry)
    (n : ℕ) (rs' : List Tree) (rs : List NormRule)
    (hrs : List.Forall₂ RRel rs' rs) :
    KRel («Tactics.instsLast» (leaf (encDepth m)) (encGlobals G)
        (E.toList.map encEntry) (leaf n) rs')
      (fun extra ↦ Tactics.byMode m G E n (extra ++ rs)) := fun ex' ex hex ↦ by
  simp only [«Tactics.instsLast», template, appendNR_eq]
  exact byMode_eq m G E n _ _ (List.rel_append hex hrs)

/-- The mirror's round of the instance search, after rules added, at related rules and a
related prover from rules for the next round. -/
theorem instsRound_rel (m : Internal.Depth) (G : Internal.Globals) (E : Array Internal.Entry)
    (n : ℕ) (rs' : List Tree) (rs : List NormRule)
    (hrs : List.Forall₂ RRel rs' rs) (hs : ℕ)
    (next' : List Tree →
      List Tree → List Tree → Tree → Tree → Tree)
    (next : List NormRule → Internal.Prover) (hn : KRel next' next) :
    KRel («Tactics.instsRound» (leaf (encDepth m)) (encGlobals G)
        (E.toList.map encEntry) (leaf n) rs' (leaf hs) next')
      (fun extra Γ Φ t u ↦ (Tactics.byMode m G E n (extra ++ rs) Γ Φ t u).orElse fun _ ↦
        Tactics.byInstsOnce m G E n (extra ++ rs) hs (fun ex ↦ next (extra ++ ex)) Γ Φ t u) := by
  intro ex' ex hex Γ Φ t u
  have hr := List.rel_append hex hrs
  have hI := byInstsOnce_eq m G E n _ _ hr hs (fun a ↦ next' (ex' ++ a)) _
    (fun a' a ha ↦ hn _ _ (List.rel_append hex ha)) Γ Φ t u
  simp only [«Tactics.instsRound», template, appendNR_eq, byMode_eq m G E n _ _ hr Γ Φ t u]
  rcases Tactics.byMode m G E n (ex ++ rs) Γ Φ t u with _ | d
  · exact (ite_eq_right fun h ↦ h rfl).trans hI
  · rfl

/-- The mirror's proof by three rounds of the instance search, at related rules. -/
theorem byInsts_eq (m : Internal.Depth) (G : Internal.Globals) (E : Array Internal.Entry)
    (n : ℕ) (rs' : List Tree) (rs : List NormRule)
    (hrs : List.Forall₂ RRel rs' rs) (hs : ℕ) :
    PRel («Tactics.byInsts» (leaf (encDepth m)) (encGlobals G)
        (E.toList.map encEntry) (leaf n) rs' (leaf hs))
      (Tactics.byInsts m G E n rs hs) :=
  instsRound_rel m G E n rs' rs hrs hs _ _ (instsRound_rel m G E n rs' rs hrs hs _ _
    (instsRound_rel m G E n rs' rs hrs hs _ _ (instsLast_rel m G E n rs' rs hrs))) [] [] .nil

/-- The mirror's test that some encoded hypothesis among the first mentions a variable. -/
theorem mentionsAny_rel (hs : ℕ) (Φ : List Term) :
    SkipRel (fun i ↦ «Base.anyT» (fun x ↦ «Tactics.mentions» x i)
        («Base.take» (leaf hs) (Φ.map encTerm)))
      (fun i ↦ (Φ.take hs).any (Tactics.mentions · i)) := fun i ↦ by
  simp only [take_eq, ← List.map_take, «Base.anyT», foldr_eq, List.foldr_map]
  exact (Φ.take hs).rec rfl fun x xs ih ↦ by
    rw [List.foldr_cons, ih, mentions_eq, or_eq, List.any_cons]

/-- The mirror's iterate of a step of provers from a prover and the recursion of a step of
provers from a prover are related when the starts are and the steps preserve the relation. -/
theorem repeat_rel (step' : (List Tree → List Tree → Tree → Tree → Tree) →
      List Tree → List Tree → Tree → Tree → Tree)
    (step : Internal.Prover → Internal.Prover) (base' : List Tree → List Tree → Tree → Tree → Tree)
    (base : Internal.Prover) (hb : PRel base' base)
    (hs : ∀ r' r, PRel r' r → PRel (step' r') (step r)) (d : ℕ) :
    PRel (Nat.repeat step' d base') (d.rec base fun _ r ↦ step r) :=
  d.rec hb fun _ ih ↦ hs _ _ ih

/-- The mirror's proof by the instance search, or else by case analysis of a variable the sides'
normal forms are stuck on, each case the same way, to a depth, at related rules. -/
theorem byAuto_eq (G : Internal.Globals) (E : Array Internal.Entry) (n : ℕ)
    (rs' : List Tree) (rs : List NormRule)
    (hrs : List.Forall₂ RRel rs' rs) (d : ℕ) (m : Internal.Depth) :
    PRel («Tactics.byAuto» (encGlobals G) (E.toList.map encEntry) (leaf n) rs'
        (leaf d) (leaf (encDepth m)))
      (Tactics.byAuto G E n rs d m) := by
  have hE : ∀ Γ Φ t, «Prover.eval» (encGlobals G) (E.toList.map encEntry) (leaf n) rs'
      (leaf 4096) (leaf (encDepth m)) Γ (Φ.map encTerm) (encTerm t) =
      encOpt ((Internal.evalC G E n rs 4096 m Γ Φ t).map encTCB) :=
    evalC_eq G E n rs' rs hrs 4096 m
  intro Γ₀ Φ₀ t₀ u₀
  simp only [«Tactics.byAuto», template, Tactics.byAuto, length_eq, List.length_map, iter_leaf]
  refine (?_ : PRel _ _) Γ₀ Φ₀ t₀ u₀
  generalize Φ₀.length = hs
  refine repeat_rel _ _ _ _ (byInsts_eq m G E n rs' rs hrs hs) (fun rec' rec hrec ↦ ?_) d
  have hrec' : ∀ Γ Φ t u, rec' Γ (Φ.map encTerm) (encTerm t) (encTerm u) =
      encOpt ((rec Γ Φ t u).map encConv) := hrec
  intro Γ Φ t u
  simp only [byInsts_eq m G E n rs' rs hrs hs Γ Φ t u]
  rcases Tactics.byInsts m G E n rs hs Γ Φ t u with _ | q
  swap
  · rfl
  have h0 : SkipRel (fun _ ↦ leaf 0) fun _ ↦ false := fun _ ↦ rfl
  have hn : ∀ x, «Tactics.orO» (encOpt none) x = x := fun _ ↦ rfl
  rw [Option.map_none, hn, Option.orElse_none]
  tac_simp [hE]
  rcases Internal.evalC G E n rs 4096 m Γ Φ t with _ | ⟨t', dt, _⟩
  · rfl
  tac_simp [hE]
  rcases Internal.evalC G E n rs 4096 m Γ Φ u with _ | ⟨u', du, _⟩
  · rfl
  tac_simp [p1_encTCB, stuckVar_eq _ _ (mentionsAny_rel hs Φ), stuckVar_eq _ _ h0, orO_eq]
  generalize ((Tactics.stuckVar (fun i ↦ (Φ.take hs).any (Tactics.mentions · i)) t').orElse
    fun _ ↦ Tactics.stuckVar (fun i ↦ (Φ.take hs).any (Tactics.mentions · i)) u').orElse
    (fun _ ↦ (Tactics.stuckVar (fun _ ↦ false) t').orElse
      fun _ ↦ Tactics.stuckVar (fun _ ↦ false) u') = oi
  rcases oi with _ | i
  · rfl
  tac_simp []
  rcases Γ[i]? with _ | c
  · rfl
  tac_simp [listPart_eq]
  rcases Internal.listPart c with _ | a
  · tac_simp [coprodParts_eq]
    rcases Internal.coprodParts c with _ | p
    · rfl
    · exact bySplit2_eq 3 4 i rec' rec' rec rec hrec hrec Γ Φ t u
  · exact byListSplit_eq G n i rec' rec' rec rec hrec hrec Γ Φ t u

/-! Trees. -/

/-- The mirror's step of the unfolding of trees, the library's. -/
theorem unnodeStep_eq : «Tactics.unnodeStep» = encTerm Tactics.unnodeStep := by
  simp only [«Tactics.unnodeStep», template, Tactics.unnodeStep,
    GebTests.Prototypes.FreeTopos.Agreement.Translation.lib_eq, nth_eq, List.getElem?_map]
  change _ = encTerm (match Translation.lib[4]? with
    | some d => d.body.children.headD Term.star
    | none => Term.star)
  rcases Translation.lib[4]? with _ | dd
  · rfl
  · simp only [Option.map_some, isSome_eq, Option.isSome_some, ofBool_true, label_leaf, ne_eq,
      one_ne_zero, not_false_eq_true, ↓reduceIte, tmpl_fromMaybe_eq,
      Option.getD_some, ldBody_eq, mArgs_eq]
    rcases dd.body.children with _ | ⟨x, xs⟩ <;> rfl

/-- The mirror's unfolding of an encoded tree. -/
@[simp] theorem unnodeU_eq (t : Term) :
    «Tactics.unnodeU» (encTerm t) = encTerm (Tactics.unnodeU t) := by
  simp only [«Tactics.unnodeU», template, unnodeStep_eq, mRoseRec_eq]
  rfl

/-- The variables a child of a node binds, at its position, whatever the node's arity. -/
def anyB (l : Internal.Label) (i : ℕ) : ℕ := match l with
  | .lam _ => 1
  | .natRec => if i = 1 then 1 else 0
  | .listRec => if i = 1 then 2 else 0
  | .roseRec _ => if i = 0 then 1 else 0
  | _ => 0

/-- The mirror's variables a child of a node binds, whatever the node's arity. -/
@[simp] theorem anyBound_eq (l : Internal.Label) (i : ℕ) :
    «Tactics.anyBound» (leaf (labelData l).1) (leaf i) = leaf (anyB l i) := by
  cases l <;> mirror_simp [«Tactics.anyBound», labelData, anyB, beq_iff_eq]
  all_goals split <;> rfl

/-- The mirror's results of a node's children at an index raised by the variables each binds. -/
theorem kidsAt_eq {β : Type} (e : β → Tree) (l : Internal.Label) (v : Tree → Tree) (d : ℕ) :
    ∀ xs : List (Term × (Tree → Tree) × (ℕ → β)), (∀ x ∈ xs, ∀ d, x.2.1 (leaf d) = e (x.2.2 d)) →
      ∀ i : ℕ, «Tactics.kidsAt» (leaf (labelData l).1) (v :: xs.map fun x ↦ x.2.1) (leaf d)
        (leaf i) = ((xs.zipIdx i).map fun p ↦ p.1.2.2 (d + anyB l p.2)).map e := by
  simp only [«Tactics.kidsAt», foldr_eq, ofTail_eq, List.tail_cons]
  exact List.rec (fun _ _ ↦ rfl) fun x xs ih hx i ↦ by
    simp only [List.map_cons, List.foldr_cons, anyBound_eq, add_leaf, List.zipIdx_cons]
    rw [ih (fun y hy ↦ hx y (List.mem_cons_of_mem x hy)) (i + 1), hx x List.mem_cons_self]

/-- The mirror's results of a node's children, where the index each child reads is that of
{lit}`G` at its position. -/
theorem kidsAt_G {β : Type} (e : β → Tree) (l : Internal.Label) (v : Tree → Tree) (d : ℕ)
    (xs : List (Term × (Tree → Tree) × (ℕ → β))) (hx : ∀ x ∈ xs, ∀ d, x.2.1 (leaf d) = e (x.2.2 d))
    (G : ℕ → ℕ) (hG : ∀ k, d + anyB l k = G k) :
    «Tactics.kidsAt» (leaf (labelData l).1) (v :: xs.map fun x ↦ x.2.1) (leaf d) (leaf 0) =
      ((xs.map fun x ↦ (x.1, x.2.2)).zipIdx.map fun x ↦ x.1.2 (G x.2)).map e := by
  rw [kidsAt_eq e l v d xs hx 0]
  simp only [hG, List.zipIdx_map, List.map_map, Function.comp_def, Prod.map, id_eq]

/-- The mirror's results of a node's children, each binding the same number of variables. -/
theorem kidsAt_const {β : Type} (e : β → Tree) (l : Internal.Label) (v : Tree → Tree) (d : ℕ)
    (xs : List (Term × (Tree → Tree) × (ℕ → β))) (hx : ∀ x ∈ xs, ∀ d, x.2.1 (leaf d) = e (x.2.2 d))
    (b : ℕ) (hb : ∀ k, anyB l k = b) :
    «Tactics.kidsAt» (leaf (labelData l).1) (v :: xs.map fun x ↦ x.2.1) (leaf d) (leaf 0) =
      ((xs.map fun x ↦ (x.1, x.2.2)).map fun x ↦ x.2 (d + b)).map e := by
  rw [kidsAt_eq e l v d xs hx 0]
  simp only [hb, List.map_map, Function.comp_def]
  exact map_zipIdx_fst (fun x : Term × (Tree → Tree) × (ℕ → β) ↦ e (x.2.2 (d + b))) xs 0

/-- The mirror's rewriting of an encoded term in which a tree rebuilt from the unfolding of a
variable stands for the variable, back to the term. -/
theorem occRewrite_eq (lk i : ℕ) (t : Term) (d : ℕ) :
    «Tactics.occRewrite» (leaf lk) (leaf i) (encTerm t) (leaf d) =
      encConv (Tactics.occRewrite lk i t d) := by
  simp only [«Tactics.occRewrite», template, Tactics.occRewrite]
  refine para_enc _ _ (fun (v : Tree → Tree) (w : ℕ → ConvDeriv) ↦ ∀ d, v (leaf d) = encConv (w d))
    («Tactics.occStep» (leaf lk) (leaf i)) _ (fun l v xs hx d ↦ ?_) t d
  change «Tactics.occStep» (leaf lk) (leaf i)
    (encTerm (RoseTree.node l (xs.map Prod.fst))) _ (leaf d) = _
  have hG := kidsAt_G encConv l v d xs hx
  have hC := kidsAt_const encConv l v d xs hx
  cases l with
  | var k =>
    mirror_simp [«Tactics.occStep», labelData, mD_eq, label_encTerm]
    by_cases h : k = i + d
    · tac_simp [h, beq_self_eq_true, ↓reduceIte, ite_true]
      rfl
    · tac_simp [h, beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, ite_false]
  | lam a =>
    mirror_simp [«Tactics.occStep», label_encTerm, hC 1 fun _ ↦ rfl]
    mirror_simp [labelData]
    tac_simp [List.map_map]
  | natRec =>
    mirror_simp [«Tactics.occStep», label_encTerm,
      hG (fun k ↦ if k = 1 then d + 1 else d) fun k ↦ by simp only [anyB]; split <;> rfl]
    mirror_simp [labelData]
    tac_simp [List.map_map]
  | listRec =>
    mirror_simp [«Tactics.occStep», label_encTerm,
      hG (fun k ↦ if k = 1 then d + 2 else d) fun k ↦ by simp only [anyB]; split <;> rfl]
    mirror_simp [labelData]
    tac_simp [List.map_map]
  | roseRec c =>
    mirror_simp [«Tactics.occStep», label_encTerm,
      hG (fun k ↦ if k = 0 then d + 1 else d) fun k ↦ by simp only [anyB]; split <;> rfl]
    mirror_simp [labelData]
    tac_simp [List.map_map]
  | _ =>
    mirror_simp [«Tactics.occStep», label_encTerm, hC 0 fun _ ↦ rfl]
    mirror_simp [labelData, mArgs_eq, uses_eq, allT_label, Nat.add_zero]
    simp only [Bool.beq_eq_decide_eq]
    split <;> tac_simp [List.map_map]

/-- The mirror's abstraction, over a new variable of a type, of an encoded term's occurrences of
an encoded term. -/
@[simp] theorem abstractTerm_eq (b : Tree) (x y : Term) :
    «Tactics.abstractTerm» b (encTerm x) (encTerm y) =
      encTerm (Tactics.abstractTerm b x y) := by
  simp only [«Tactics.abstractTerm», template, Tactics.abstractTerm, weaken1_eq]
  have hgo : ∀ (w : Term) (d : ℕ), Const.para («Tactics.absStep»
      (encTerm (Internal.weaken1 x))) (encTerm w) (leaf d) =
      encTerm (RoseTree.para (fun l cs d ↦
        if RoseTree.node l (cs.map (·.1)) = Term.rename (Internal.weaken1 x) (· + d) then
          Term.var d else
        match l with
        | .lam _ => RoseTree.node l (cs.map fun (_, r) ↦ r (d + 1))
        | .natRec => RoseTree.node l (cs.zipIdx.map fun ((_, r), k) ↦
            r (if k = 1 then d + 1 else d))
        | .listRec => RoseTree.node l (cs.zipIdx.map fun ((_, r), k) ↦
            r (if k = 1 then d + 2 else d))
        | .roseRec _ => RoseTree.node l (cs.zipIdx.map fun ((_, r), k) ↦
            r (if k = 0 then d + 1 else d))
        | _ => RoseTree.node l (cs.map fun (_, r) ↦ r d)) w d) := fun w d ↦ by
    refine para_enc _ _ (fun (v : Tree → Tree) (w : ℕ → Term) ↦ ∀ d, v (leaf d) = encTerm (w d))
      («Tactics.absStep» (encTerm (Internal.weaken1 x))) _ (fun l v xs hx d ↦ ?_) w d
    change «Tactics.absStep» (encTerm (Internal.weaken1 x))
      (encTerm (RoseTree.node l (xs.map Prod.fst))) _ (leaf d) = _
    have hG := kidsAt_G encTerm l v d xs hx
    have hC := kidsAt_const encTerm l v d xs hx
    have hn : «Language.rename» (encTerm (Internal.weaken1 x))
        (fun j ↦ Const.add j (leaf d)) = encTerm (Term.rename (Internal.weaken1 x) (· + d)) :=
      rename_eq _ _ _ fun _ ↦ rfl
    simp only [«Tactics.absStep», template, hn, equal_eq, encTerm_eq_iff, List.map_map,
      Function.comp_def]
    by_cases h : RoseTree.node l (xs.map fun x ↦ x.1) = (Internal.weaken1 x).rename (· + d)
    · simp only [h, decide_true, ofBool_true, label_leaf, ne_eq, one_ne_zero, not_false_eq_true,
        ↓reduceIte, mVar_eq]
    simp only [h, decide_false, ofBool_false, label_leaf, ne_eq, not_true_eq_false, ↓reduceIte]
    cases l with
    | lam a =>
      mirror_simp [label_encTerm, encTerm_node, hC 1 fun _ ↦ rfl]
    | natRec =>
      mirror_simp [label_encTerm, encTerm_node,
        hG (fun k ↦ if k = 1 then d + 1 else d) fun k ↦ by simp only [anyB]; split <;> rfl]
    | listRec =>
      mirror_simp [label_encTerm, encTerm_node,
        hG (fun k ↦ if k = 1 then d + 2 else d) fun k ↦ by simp only [anyB]; split <;> rfl]
    | roseRec c =>
      mirror_simp [label_encTerm, encTerm_node,
        hG (fun k ↦ if k = 0 then d + 1 else d) fun k ↦ by simp only [anyB]; split <;> rfl]
    | _ =>
      mirror_simp [label_encTerm, encTerm_node, hC 0 fun _ ↦ rfl]
      mirror_simp [labelData, List.map_map, Function.comp_def, Nat.add_zero]
  rw [hgo (Internal.weaken1 y) 0, mLam_eq]
  rfl

/-- The mirror's tree constructor at an encoded pair. -/
@[simp] theorem nodeT_eq (p : Term) :
    «Translation.nodeT» (encTerm p) = encTerm (Translation.nodeT p) :=
  mArr_eq 2 [Translation.bitsTy] p

/-- The mirror's type of trees. -/
theorem treeTy_eq : «Translation.treeTy» = Translation.treeTy := rfl

/-- The mirror's type of bitstrings. -/
theorem bitsTy_eq : «Translation.bitsTy» = Translation.bitsTy := rfl

/-- The mirror's type of lists. -/
theorem list_eq (a : Tree) : «Theory.list» a = Geb.FreeTopos.list a := rfl

/-- The mirror's proof by case analysis on a tree variable, by a related prover. -/
theorem byTreeSplit_eq (lk i : ℕ) (p' : List Tree → List Tree → Tree → Tree → Tree)
    (p : Internal.Prover) (hp : PRel p' p) :
    PRel («Tactics.byTreeSplit» (leaf lk) (leaf i) p') (Tactics.byTreeSplit lk i p) := by
  have hp' : ∀ Γ Φ t u, p' Γ (Φ.map encTerm) (encTerm t) (encTerm u) =
      encOpt ((p Γ Φ t u).map encConv) := hp
  intro Γ Φ t u
  simp only [«Tactics.byTreeSplit», template, Tactics.byTreeSplit]
  tac_simp []
  rcases Γ[i]? with _ | c
  · rfl
  by_cases hc : c = Translation.treeTy
  · subst hc
    tac_simp [equal_eq, treeTy_eq, bitsTy_eq, list_eq, abstractVar_eq, nodeT_eq, mPair_eq, hp',
      mLam_eq, mFst_eq, mSnd_eq, unnodeU_eq, occRewrite_eq, decide_true, ofBool_true,
      label_leaf, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, not_true_eq_false]
    rcases p _ _ _ _ with _ | q <;> rfl
  · tac_simp [equal_eq, treeTy_eq, hc, decide_false, ofBool_false, label_leaf, ne_eq,
      not_true_eq_false, not_false_eq_true, ↓reduceIte]

/-- The mirror's proof by case analysis of a variable, a list, a coproduct or a tree, each case
by a related prover. -/
theorem splitStuck_eq (G : Internal.Globals) (n lk i : ℕ)
    (rec' : List Tree → List Tree → Tree → Tree → Tree) (rec : Internal.Prover)
    (hrec : PRel rec' rec) :
    PRel («Tactics.splitStuck» (encGlobals G) (leaf n) (leaf lk) (leaf i) rec' rec')
      (Tactics.splitStuck G n lk i rec) := by
  intro Γ Φ t u
  simp only [«Tactics.splitStuck», template, Tactics.splitStuck]
  tac_simp []
  rcases Γ[i]? with _ | c
  · rfl
  tac_simp [listPart_eq]
  rcases Internal.listPart c with _ | a
  · tac_simp [coprodParts_eq]
    rcases Internal.coprodParts c with _ | pc
    · by_cases hc : c = Translation.treeTy
      · subst hc
        tac_simp [equal_eq, treeTy_eq, decide_true, ofBool_true, label_leaf, ne_eq, one_ne_zero,
          not_false_eq_true, ↓reduceIte]
        exact byTreeSplit_eq lk i rec' rec hrec Γ Φ t u
      · tac_simp [equal_eq, treeTy_eq, hc, decide_false, ofBool_false, label_leaf, ne_eq,
          not_true_eq_false, ↓reduceIte]
        rfl
    · exact bySplit2_eq 3 4 i rec' rec' rec rec hrec hrec Γ Φ t u
  · exact byListSplit_eq G n i rec' rec' rec rec hrec hrec Γ Φ t u

/-- The mirror's proof by reduction to one normal form, with the instances of the hypotheses where
there are any, or else by case analysis of a variable the normal forms are stuck on, a list, a
coproduct or a tree, each case the same way, to a depth, at related rules. -/
theorem byAutoT_eq (G : Internal.Globals) (E : Array Internal.Entry) (n lk : ℕ)
    (rs' : List Tree) (rs : List NormRule)
    (hrs : List.Forall₂ RRel rs' rs) (d : ℕ) (m : Internal.Depth) :
    PRel («Tactics.byAutoT» (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf lk)
        rs' (leaf d) (leaf (encDepth m)))
      (Tactics.byAutoT G E n lk rs d m) := by
  have hE : ∀ Γ Φ t, «Prover.eval» (encGlobals G) (E.toList.map encEntry) (leaf n) rs'
      (leaf 4096) (leaf (encDepth m)) Γ (Φ.map encTerm) (encTerm t) =
      encOpt ((Internal.evalC G E n rs 4096 m Γ Φ t).map encTCB) :=
    evalC_eq G E n rs' rs hrs 4096 m
  have h0 : SkipRel (fun _ ↦ leaf 0) fun _ ↦ false := fun _ ↦ rfl
  have hn : ∀ x, «Tactics.orO» (encOpt none) x = x := fun _ ↦ rfl
  intro Γ₀ Φ₀ t₀ u₀
  simp only [«Tactics.byAutoT», template, Tactics.byAutoT, length_eq, List.length_map, iter_leaf]
  refine (?_ : PRel _ _) Γ₀ Φ₀ t₀ u₀
  generalize Φ₀.length = hs
  have hV : ∀ Γ Φ t u, (if (Const.eq (leaf hs) (leaf 0)).label ≠ 0 then «Prelude.none»
      else «Tactics.byInsts» (leaf (encDepth m)) (encGlobals G)
        (E.toList.map encEntry) (leaf n) rs' (leaf hs) Γ (Φ.map encTerm) (encTerm t)
        (encTerm u)) =
      encOpt ((if hs = 0 then none else Tactics.byInsts m G E n rs hs Γ Φ t u).map encConv) := by
    intro Γ Φ t u
    by_cases h : hs = 0
    · subst h
      rfl
    · simp only [eq_leaf, h, beq_false_of_ne h, ofBool_false, label_leaf, ne_eq,
        not_true_eq_false, ↓reduceIte]
      exact byInsts_eq m G E n rs' rs hrs hs Γ Φ t u
  refine repeat_rel _ _ _ _ ?_ (fun rec' rec hrec ↦ ?_) d
  · intro Γ Φ t u
    beta_reduce
    rw [hV]
    tac_simp [hE]
    rcases Internal.evalC G E n rs 4096 m Γ Φ t with _ | ⟨t', dt, _⟩
    · exact hn _
    tac_simp [hE]
    rcases Internal.evalC G E n rs 4096 m Γ Φ u with _ | ⟨u', du, _⟩
    · exact hn _
    tac_simp [p1_encTCB, p2_encTCB, equal_eq, encTerm_eq_iff]
    by_cases htu : t' = u'
    · simp only [htu, decide_true, ofBool_true, label_leaf, ne_eq, one_ne_zero,
        not_false_eq_true, ↓reduceIte]
      rfl
    · simp only [htu, decide_false, ofBool_false, label_leaf, ne_eq, not_true_eq_false,
        ↓reduceIte]
      exact hn _
  · have hrec' : ∀ Γ Φ t u, rec' Γ (Φ.map encTerm) (encTerm t) (encTerm u) =
        encOpt ((rec Γ Φ t u).map encConv) := hrec
    intro Γ Φ t u
    beta_reduce
    tac_simp [hE]
    rcases Internal.evalC G E n rs 4096 m Γ Φ t with _ | ⟨t', dt, _⟩
    · rfl
    tac_simp [hE]
    rcases Internal.evalC G E n rs 4096 m Γ Φ u with _ | ⟨u', du, _⟩
    · rfl
    tac_simp [p1_encTCB, p2_encTCB, equal_eq, encTerm_eq_iff]
    by_cases htu : t' = u'
    · simp only [htu, decide_true, ofBool_true, label_leaf, ne_eq, one_ne_zero,
        not_false_eq_true, ↓reduceIte]
      rfl
    simp only [ne_eq, none_eq] at hV
    simp only [htu, decide_false, ofBool_false, label_leaf, ne_eq, not_true_eq_false,
      ↓reduceIte, hV]
    generalize (if hs = 0 then none else Tactics.byInsts m G E n rs hs Γ Φ t u) = oB
    rcases oB with _ | q
    swap
    · rfl
    rw [Option.map_none, hn, Option.orElse_none]
    tac_simp [stuckVar_eq _ _ (mentionsAny_rel hs Φ), stuckVar_eq _ _ h0, orO_eq]
    generalize ((Tactics.stuckVar (fun i ↦ (Φ.take hs).any (Tactics.mentions · i)) t').orElse
      fun _ ↦ Tactics.stuckVar (fun i ↦ (Φ.take hs).any (Tactics.mentions · i)) u').orElse
      (fun _ ↦ (Tactics.stuckVar (fun _ ↦ false) t').orElse
        fun _ ↦ Tactics.stuckVar (fun _ ↦ false) u') = oi
    rcases oi with _ | i
    · rfl
    exact splitStuck_eq G n lk i rec' rec hrec Γ Φ t u

/-- The mirror's proof by reduction to one weak normal form, or else by case analysis of a
variable the normal forms are stuck on, a folded conditional's test among them, each case the
same way, to a depth, at related rules. -/
theorem byAutoC_eq (G : Internal.Globals) (E : Array Internal.Entry) (n lk : ℕ)
    (rs' : List Tree) (rs : List NormRule)
    (hrs : List.Forall₂ RRel rs' rs) (d : ℕ) :
    PRel («Tactics.byAutoC» (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf lk)
        rs' (leaf d))
      (Tactics.byAutoC G E n lk rs d) := by
  have hE : ∀ Γ Φ t, «Prover.eval» (encGlobals G) (E.toList.map encEntry) (leaf n) rs'
      (leaf 4096) (leaf 1) Γ (Φ.map encTerm) (encTerm t) =
      encOpt ((Internal.evalC G E n rs 4096 .weak Γ Φ t).map encTCB) :=
    evalC_eq G E n rs' rs hrs 4096 .weak
  have h0 : SkipRel (fun _ ↦ leaf 0) fun _ ↦ false := fun _ ↦ rfl
  have hn : ∀ x, «Tactics.orO» (encOpt none) x = x := fun _ ↦ rfl
  simp only [«Tactics.byAutoC», template, Tactics.byAutoC, iter_leaf]
  refine repeat_rel _ _ _ _ (byWeak_eq G E n rs' rs hrs) (fun rec' rec hrec ↦ ?_) d
  intro Γ Φ t u
  beta_reduce
  rw [byWeak_eq G E n rs' rs hrs Γ Φ t u]
  rcases Tactics.byWeak G E n rs Γ Φ t u with _ | q
  swap
  · rfl
  rw [Option.map_none, hn, Option.orElse_none]
  tac_simp [hE]
  rcases Internal.evalC G E n rs 4096 .weak Γ Φ t with _ | ⟨t', dt, _⟩
  · rfl
  tac_simp [hE]
  rcases Internal.evalC G E n rs 4096 .weak Γ Φ u with _ | ⟨u', du, _⟩
  · rfl
  tac_simp [p1_encTCB, stuckVarC_eq _ _ h0, orO_eq]
  generalize (Tactics.stuckVarC (fun _ ↦ false) t').orElse
    (fun _ ↦ Tactics.stuckVarC (fun _ ↦ false) u') = oi
  rcases oi with _ | i
  · rfl
  exact splitStuck_eq G n lk i rec' rec hrec Γ Φ t u

/-- The mirror's proof that a conditional is the conditional with a term's occurrences rewritten
in its first branch, by absorption and a derivation of the rewriting under the mask. -/
@[simp] theorem maskRwD_eq (a b : Tree) (ab : ℕ) (dM : ConvDeriv) (c d x x' z y : Term) :
    «Tactics.maskRwD» a b (leaf ab) (encConv dM) (encTerm c) (encTerm d) (encTerm x)
        (encTerm x') (encTerm z) (encTerm y) =
      encConv (Tactics.maskRwD a b ab dM c d x x' z y) := by
  simp only [«Tactics.maskRwD», template, Tactics.maskRwD]
  tac_simp [abstractTerm_eq, GebTests.Prototypes.FreeTopos.Agreement.Translation.condT_eq,
    «Theory.l5»]
  rfl

/-- The mirror's proof that a conditional is the conditional with a term's occurrences rewritten
in its first branch, by a masked lemma. -/
@[simp] theorem maskRw_eq (a b : Tree) (ab j : ℕ) (θ : List Tree) (σ : List Term)
    (c d x x' z y : Term) :
    «Tactics.maskRw» a b (leaf ab) (leaf j) θ (σ.map encTerm) (encTerm c) (encTerm d)
        (encTerm x) (encTerm x') (encTerm z) (encTerm y) =
      encConv (Tactics.maskRw a b ab j θ σ c d x x' z y) := by
  simp only [«Tactics.maskRw», template, Tactics.maskRw, ← maskRwD_eq]
  tac_simp []
  rfl

/-- A rewriting under a mask: the subterm, its rewriting and the derivation of their equation. -/
def encMask (p : Term × Term × ConvDeriv) : Tree :=
  RoseTree.node 0 [encTerm p.1, encTerm p.2.1, encConv p.2.2]

/-- The mirror's rewriting of a conditional subterm by a hypothesis under its mask. -/
theorem maskAt_eq (ab cs : ℕ) (Φ : List Term) (a : Tree) (c y d S : Term) (i : ℕ) :
    «Tactics.maskAt» (leaf ab) (leaf cs) (Φ.map encTerm) a (encTerm c) (encTerm y)
        (encTerm d) (encTerm S) (leaf i) =
      encOpt ((Tactics.maskAt ab cs Φ a c y d S i).map encMask) := by
  simp only [«Tactics.maskAt», template, Tactics.maskAt]
  tac_simp [eqParts_eq]
  rcases Φ[i]? with _ | φ
  · rfl
  tac_simp [eqParts_eq]
  rcases Internal.eqParts φ with _ | ⟨L, R⟩
  · rfl
  tac_simp [p1_eq, p2_eq, condParts_eq]
  rcases Tactics.condParts L with _ | ⟨b, c', x, z⟩
  · rfl
  tac_simp [encCond, at_eq, equal_eq, encTerm_eq_iff, not_eq, List.getD_cons_succ,
    List.getD_cons_zero]
  by_cases hc : c' = c
  swap
  · simp only [hc, decide_false, Bool.not_false, ofBool_true, label_leaf, ne_eq, one_ne_zero,
      not_false_eq_true, ↓reduceIte]
    rfl
  subst hc
  simp only [decide_true, Bool.not_true, ofBool_false, label_leaf, ne_eq, not_true_eq_false,
    ↓reduceIte]
  rcases Tactics.condParts R with _ | ⟨b₂, c'', x', z'⟩
  · by_cases hR : R = z
    swap
    · simp only [Option.map_none, isSome_eq, Option.isSome_none, ofBool_false, label_leaf,
        not_true_eq_false, ↓reduceIte, hR, decide_false, bindO_eq, Option.elim_none]
    subst hR
    simp only [Option.map_none, isSome_eq, Option.isSome_none, ofBool_false, ofBool_true,
      label_leaf, not_true_eq_false, ↓reduceIte, decide_true, one_ne_zero, not_false_eq_true,
      bindO_eq, Option.elim_some, pr_eq, p1_eq, p2_eq, encTerm_eq_iff, abstractTerm_eq, mArgs_eq]
    by_cases hx : x = R
    · simp only [hx, decide_true, ofBool_true, label_leaf, one_ne_zero, not_false_eq_true,
        ↓reduceIte]
      rfl
    simp only [hx, decide_false, ofBool_false, label_leaf, not_true_eq_false, ↓reduceIte]
    rcases (Tactics.abstractTerm b x y).children with _ | ⟨h, rest⟩
    · rfl
    mirror_simp [uses_eq, List.head?_cons, Option.bind_some, beq_iff_eq]
    by_cases hu : Internal.uses h 0 = 0
    · simp only [hu, ↓reduceIte]
      rfl
    simp only [hu, ↓reduceIte, Option.map_some, encMask, ← maskRwD_eq, subst_instVar,
      GebTests.Prototypes.FreeTopos.Agreement.Translation.condT_eq]
    tac_simp []
    rfl
  · simp only [Option.map_some, isSome_eq, Option.isSome_some, ofBool_true, label_leaf,
      one_ne_zero, not_false_eq_true, ↓reduceIte, 
      tmpl_fromMaybe_eq, Option.getD_some, encCond, RoseTree.children_node,
      List.getD_cons_succ, List.getD_cons_zero, encTerm_eq_iff, and_eq, ← Bool.decide_and]
    by_cases h2 : c'' = c' ∧ z' = z
    swap
    · simp only [h2, decide_false, ofBool_false, label_leaf, not_true_eq_false, ↓reduceIte,
        bindO_eq, Option.elim_none]
      rfl
    simp only [h2, decide_true, and_self, ofBool_true, label_leaf, one_ne_zero,
      not_false_eq_true, ↓reduceIte, bindO_eq, Option.elim_some, pr_eq, p1_eq, p2_eq,
      encTerm_eq_iff, abstractTerm_eq, mArgs_eq]
    by_cases hx : x = x'
    · simp only [hx, decide_true, ofBool_true, label_leaf, one_ne_zero, not_false_eq_true,
        ↓reduceIte]
      rfl
    simp only [hx, decide_false, ofBool_false, label_leaf, not_true_eq_false, ↓reduceIte]
    rcases (Tactics.abstractTerm b x y).children with _ | ⟨h, rest⟩
    · rfl
    mirror_simp [uses_eq, List.head?_cons, Option.bind_some, beq_iff_eq]
    by_cases hu : Internal.uses h 0 = 0
    · simp only [hu, ↓reduceIte]
      rfl
    simp only [hu, ↓reduceIte, Option.map_some, encMask, ← maskRwD_eq, subst_instVar,
      GebTests.Prototypes.FreeTopos.Agreement.Translation.condT_eq]
    tac_simp []
    rfl

/-- The mirror's rewriting of the first conditional subterm of an encoded term by a hypothesis
under its mask, the latest hypothesis first. -/
theorem maskSub_eq (ab cs : ℕ) (Φ : List Term) (w : Term) :
    «Tactics.maskSub» (leaf ab) (leaf cs) (Φ.map encTerm) (encTerm w) =
      encOpt ((Tactics.maskSub ab cs Φ w).map encMask) := by
  simp only [«Tactics.maskSub», template, Tactics.maskSub, openSubterms_eq]
  refine findSomeT_eq encTerm encMask _ _ (fun S ↦ ?_) _
  simp only [condParts_eq, bindO_eq]
  rcases Tactics.condParts S with _ | ⟨a, c, y, d⟩
  · rfl
  simp only [Option.map_some, Option.elim_some, Option.bind_eq_bind, Option.bind_some, encCond,
    at_eq, length_eq, List.length_map, range_eq, reverse_eq, ← List.map_reverse]
  exact findSomeT_eq leaf encMask _ _ (maskAt_eq ab cs Φ a c y d S) _

/-- The mirror's provers from added rules and provers from rules, and provers from added rules
and provers from rules, are related when they are related provers at related added rules and
related provers from rules. -/
def MSRel (ms' : List Tree →
      (List Tree →
        List Tree → List Tree → Tree → Tree → Tree) →
      List Tree → List Tree → Tree → Tree → Tree)
    (ms : List NormRule → (List NormRule → Internal.Prover) → Internal.Prover) : Prop :=
  ∀ ex' ex, List.Forall₂ RRel ex' ex → ∀ p' p, KRel p' p → PRel (ms' ex' p') (ms ex p)

/-- The mirror's iterate of a step of provers from added rules and provers from rules, and the
recursion of such a step, are related when the starts are and the steps preserve the relation. -/
theorem repeat_msRel
    (step' : (List Tree →
        (List Tree →
          List Tree → List Tree → Tree → Tree → Tree) →
        List Tree → List Tree → Tree → Tree → Tree) →
      List Tree →
        (List Tree →
          List Tree → List Tree → Tree → Tree → Tree) →
        List Tree → List Tree → Tree → Tree → Tree)
    (step : (List NormRule → (List NormRule → Internal.Prover) → Internal.Prover) →
      List NormRule → (List NormRule → Internal.Prover) → Internal.Prover)
    (base' : List Tree →
        (List Tree →
          List Tree → List Tree → Tree → Tree → Tree) →
        List Tree → List Tree → Tree → Tree → Tree)
    (base : List NormRule → (List NormRule → Internal.Prover) → Internal.Prover)
    (hb : MSRel base' base) (hs : ∀ r' r, MSRel r' r → MSRel (step' r') (step r)) (n : ℕ) :
    MSRel (Nat.repeat step' n base') (n.rec base fun _ r ↦ step r) :=
  n.rec hb fun _ ih ↦ hs _ _ ih

/-- The mirror's proof by rewriting under masks by the hypotheses up to a number of times, and
then by a related prover from rules with the rules added, at related rules. -/
theorem byMaskSubs_eq (G : Internal.Globals) (E : Array Internal.Entry) (ab cs : ℕ)
    (rs' : List Tree) (rs : List NormRule)
    (hrs : List.Forall₂ RRel rs' rs) (n : ℕ)
    (p' : List Tree →
      List Tree → List Tree → Tree → Tree → Tree)
    (p : List NormRule → Internal.Prover) (hp : KRel p' p) :
    PRel («Tactics.byMaskSubs» (encGlobals G) (E.toList.map encEntry) (leaf ab)
        (leaf cs) rs' (leaf n) p')
      (Tactics.byMaskSubs G E ab cs rs n p) := by
  simp only [«Tactics.byMaskSubs», template, Tactics.byMaskSubs, iter_leaf]
  refine repeat_msRel _ _ _ _ (fun ex' ex hex p' p hp ↦ hp ex' ex hex)
    (fun rec' rec hrec ↦ ?_) n [] [] .nil p' p hp
  intro ex' ex hex p' p hp
  beta_reduce
  simp only [appendNR_eq]
  refine byNF_eq G E 0 _ _ (List.rel_append hex hrs) .weak _ _ fun Γ Φ t u ↦ ?_
  have hp' : ∀ Γ Φ t u, p' ex' Γ (Φ.map encTerm) (encTerm t) (encTerm u) =
      encOpt ((p ex Γ Φ t u).map encConv) := hp ex' ex hex
  simp only [maskSub_eq, orO_eq]
  generalize (Tactics.maskSub ab cs Φ t).orElse (fun _ ↦ Tactics.maskSub ab cs Φ u) = oS
  rcases oS with _ | ⟨S, S', dS⟩
  · exact hp' Γ Φ t u
  have hr := hrec _ _ (.cons (hypRule_rel Φ.length) hex) p' p hp Γ (Φ ++ [Term.eq S S']) t u
  simp only [List.map_append, List.map_cons, List.map_nil] at hr
  tac_simp [encMask, isSome_eq, Option.isSome_some, ofBool_true, label_leaf, one_ne_zero,
    not_false_eq_true, ↓reduceIte, get_eq,
    tmpl_fromMaybe_eq, Option.getD_some, at_eq, List.getD_cons_succ, List.getD_cons_zero,
    append_eq, hr]
  simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte]
  rcases rec (NormRule.hyp Φ.length :: ex) p Γ (Φ ++ [S.eq S']) t u with _ | q <;> rfl

/-- The mirror's proof by generalizing an encoded term of a type, by a related prover at a new,
innermost variable. -/
theorem byGeneralize_eq (a : Tree) (c : Term) (p' : List Tree → List Tree → Tree → Tree → Tree)
    (p : Internal.Prover) (hp : PRel p' p) :
    PRel («Tactics.byGeneralize» a (encTerm c) p') (Tactics.byGeneralize a c p) := by
  have hp' : ∀ Γ Φ t u, p' Γ (Φ.map encTerm) (encTerm t) (encTerm u) =
      encOpt ((p Γ Φ t u).map encConv) := hp
  intro Γ Φ t u
  simp only [«Tactics.byGeneralize», template, Tactics.byGeneralize]
  tac_simp [abstractTerm_eq, hp', applyAbs_eq]
  rcases p (a :: Γ) (Φ.map Internal.weaken1) _ _ with _ | q <;> rfl

/-! Members of datatypes. -/

/-- The mirror's proof of an equation from its implication by a hypothesis, at a related
prover. -/
theorem byRevert_eq (o lb h : ℕ) (p' : List Tree → List Tree → Tree → Tree → Tree)
    (p : Internal.Prover) (hp : PRel p' p) :
    PRel («Tactics.byRevert» (leaf o) (leaf lb) (leaf h) p') (Tactics.byRevert o lb h p) := by
  have hp' : ∀ Γ Φ t u, p' Γ (Φ.map encTerm) (encTerm t) (encTerm u) =
      encOpt ((p Γ Φ t u).map encConv) := hp
  intro Γ Φ t u
  simp only [«Tactics.byRevert», template, Tactics.byRevert]
  tac_simp []
  rcases Φ[h]? with _ | ψ
  · rfl
  tac_simp [ttL_eq, impL_eq, hp', trueI_eq, add_leaf]
  rcases p Γ Φ _ _ with _ | d <;> rfl

/-- The mirror's conditional on a tree's label between two values, as a function. -/
theorem labelPick_eq (a : Tree) (s : Bool) :
    «Tactics.labelPick» a (ofBool s) = encTerm (Tactics.labelPick a s) := by
  cases s <;> rfl

/-- The mirror's proof of an equation from a hypothesis equating two trees whose labels select
different branches of a conditional, at related rules. -/
theorem labelClashWith_eq (G : Internal.Globals) (E : Array Internal.Entry) (n : ℕ)
    (rs' : List Tree) (rs : List NormRule) (hrs : List.Forall₂ RRel rs' rs) (h : ℕ) (s : Bool) :
    PRel («Tactics.labelClashWith» (encGlobals G) (E.toList.map encEntry) (leaf n) rs' (leaf h)
        (ofBool s))
      (Tactics.labelClashWith G E n rs h s) := by
  have hext : ∀ Γ Φ t u, «Prover.byFunExt» (encGlobals G) (leaf n)
      («Prover.byFunExt» (encGlobals G) (leaf n)
        («Tactics.byWeak» (encGlobals G) (E.toList.map encEntry) (leaf n) rs'))
      Γ (Φ.map encTerm) (encTerm t) (encTerm u) =
      encOpt ((Internal.byFunExt G n (Internal.byFunExt G n (Tactics.byWeak G E n rs))
        Γ Φ t u).map encConv) :=
    byFunExt_eq G n _ _ (byFunExt_eq G n _ _ (byWeak_eq G E n rs' rs hrs))
  intro Γ Φ t u
  simp only [«Tactics.labelClashWith», template, Tactics.labelClashWith]
  tac_simp [typeIn_eq]
  rcases Internal.typeIn G n Γ t with _ | a
  · rfl
  tac_simp [eqParts_eq]
  rcases Φ[h]? with _ | φ
  · rfl
  tac_simp [eqParts_eq]
  rcases Internal.eqParts φ with _ | ⟨l₀, l₁⟩
  · rfl
  have h₁ := hext Γ (Φ ++ [Term.eq (Term.app (Tactics.labelPick a s) l₀)
    (Term.lam a (Term.lam a (Term.var 1)))])
  simp only [List.map_append, List.map_cons, List.map_nil] at h₁
  tac_simp [p1_eq, p2_eq, labelPick_eq, mLam_eq, hext, h₁, append_eq, add_leaf]
  rcases Internal.byFunExt G n (Internal.byFunExt G n (Tactics.byWeak G E n rs)) Γ Φ _ _
    with _ | d₀
  · rfl
  tac_simp []
  rcases Internal.byFunExt G n (Internal.byFunExt G n (Tactics.byWeak G E n rs)) Γ _ _ _
    with _ | d₁ <;> rfl

/-- The mirror's proof of an equation from a hypothesis equating a tree of empty label with one of
a label that is not empty, at related rules. -/
theorem byLabelClash_eq (G : Internal.Globals) (E : Array Internal.Entry) (n : ℕ)
    (rs' : List Tree) (rs : List NormRule) (hrs : List.Forall₂ RRel rs' rs) (h : ℕ) :
    PRel («Tactics.byLabelClash» (encGlobals G) (E.toList.map encEntry) (leaf n) rs' (leaf h))
      (Tactics.byLabelClash G E n rs h) := by
  intro Γ Φ t u
  have h₀ := labelClashWith_eq G E n rs' rs hrs h false Γ Φ t u
  have h₁ := labelClashWith_eq G E n rs' rs hrs h true Γ Φ t u
  simp only [ofBool_false, ofBool_true] at h₀ h₁
  simp only [«Tactics.byLabelClash», template, Tactics.byLabelClash, h₀, h₁]
  rcases Tactics.labelClashWith G E n rs h false Γ Φ t u with _ | d <;> rfl

/-- The mirror's argument of an encoded application of the successor that is not itself one. -/
theorem succArg_eq (u : Term) :
    «Tactics.succArg» (encTerm u) = encOpt ((Tactics.succArg u).map encTerm) := by
  obtain ⟨l, cs, rfl⟩ : ∃ l cs, u = RoseTree.node l cs :=
    ⟨u.label, u.children, (RoseTree.node_label_children u).symm⟩
  cases l <;> rcases cs with _ | ⟨a, _ | ⟨b, cs⟩⟩ <;>
    mirror_simp [«Tactics.succArg», Tactics.succArg, labelData, mIs_eq, none_eq,
      beq_iff_eq, Nat.reduceEqDiff, mD_eq, mArg_eq]
  · rename_i k θ
    obtain ⟨la, as, rfl⟩ : ∃ l cs, a = RoseTree.node l cs :=
      ⟨a.label, a.children, (RoseTree.node_label_children a).symm⟩
    by_cases hk : k = 11
    · subst hk
      cases la <;> mirror_simp [labelData, label_encTerm, mD_eq, none_eq, some_eq,
        Translation.D.succ]
      rename_i k' θ'
      by_cases hk' : k' = 11
      · simp only [hk', ↓reduceIte, Option.map_none]
        rfl
      · simp only [Nat.beq_eq_true_eq, hk', ↓reduceIte, Option.map_some]
    · simp only [hk, ↓reduceIte, Translation.D.succ, Option.map_none]
  · split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      omega
    · rfl

/-- The mirror's term on which the successors of an encoded term are stuck. -/
theorem stuckLength_eq (t : Term) :
    «Tactics.stuckLength» (encTerm t) = encOpt ((Tactics.stuckLength t).map encTerm) := by
  simp only [«Tactics.stuckLength», template, Tactics.stuckLength, openSubterms_eq]
  exact findSomeT_eq encTerm encTerm _ _ succArg_eq _

/-- The mirror's introduction of an implication's antecedent, cut in in normal form, before a
related prover, at related rules. -/
theorem withMember_eq (G : Internal.Globals) (E : Array Internal.Entry) (n o lb : ℕ)
    (rs' : List Tree) (rs : List NormRule) (hrs : List.Forall₂ RRel rs' rs)
    (k' : List Tree → List Tree → Tree → Tree → Tree) (k : Internal.Prover) (hk : PRel k' k) :
    PRel («Tactics.withMember» (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf o)
        (leaf lb) rs' k')
      (Tactics.withMember G E n o lb rs k) := by
  simp only [«Tactics.withMember», template, Tactics.withMember]
  refine byImpI_eq G E o lb _ _ fun Γ Φ t u ↦ ?_
  have hw := withWeakHyps_eq G E n rs' rs hrs [Φ.length - 1] (fun _ ↦ k') (fun _ ↦ k)
    (fun _ _ _ ↦ hk) .full Γ Φ t u
  simpa only [length_eq, List.length_map, sub_leaf, single_eq, List.map_cons, List.map_nil,
    encDepth] using hw

/-- The mirror's refutation of a hypothesis of membership at a tree that is no member, at related
rules. -/
theorem refuteMember_eq (G : Internal.Globals) (E : Array Internal.Entry) (n o lb : ℕ)
    (rs' : List Tree) (rs : List NormRule) (hrs : List.Forall₂ RRel rs' rs) :
    PRel («Tactics.refuteMember» (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf o)
        (leaf lb) rs')
      (Tactics.refuteMember G E n o lb rs) := by
  simp only [«Tactics.refuteMember», template, Tactics.refuteMember]
  refine withMember_eq G E n o lb rs' rs hrs _ _ fun Γ Φ t u ↦ ?_
  have hc := byLabelClash_eq G E n rs' rs hrs (Φ.length - 1) Γ Φ t u
  simpa only [length_eq, List.length_map, sub_leaf] using hc

/-- The mirror's refutation of a hypothesis of membership at a tree of more children than its
constructor has fields, at related rules. -/
theorem refuteLonger_eq (G : Internal.Globals) (E : Array Internal.Entry) (n o lb : ℕ)
    (rs' : List Tree) (rs : List NormRule) (hrs : List.Forall₂ RRel rs' rs)
    (rsS' : List Tree) (rsS : List NormRule) (hrsS : List.Forall₂ RRel rsS' rsS) (e : ℕ) :
    PRel («Tactics.refuteLonger» (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf o)
        (leaf lb) rs' rsS' (leaf e))
      (Tactics.refuteLonger G E n o lb rs rsS e) := by
  simp only [«Tactics.refuteLonger», template, Tactics.refuteLonger]
  refine withMember_eq G E n o lb rsS' rsS hrsS _ _ fun Γ Φ t u ↦ ?_
  tac_simp [sub_leaf, stuckLength_eq]
  rcases Φ[Φ.length - 1]? with _ | ψ
  · rfl
  tac_simp [stuckLength_eq]
  rcases Tactics.stuckLength ψ with _ | s
  · rfl
  simp only [Option.map_some, Option.elim_some, Option.bind_some]
  exact byRevert_eq o lb (Φ.length - 1) _ _ (byGeneralize_eq Translation.bitsTy s _ _
    (byBits_eq G _ _ (refuteMember_eq G E n o lb rs' rs hrs) e 0)) Γ Φ t u

/-- The mirror's case analysis of a list variable to a number of elements, at related provers. -/
theorem byChildren_eq (G : Internal.Globals)
    (short' : List Tree → List Tree → Tree → Tree → Tree) (short : Internal.Prover)
    (hs : PRel short' short) (last' : Tree → List Tree → List Tree → Tree → Tree → Tree)
    (last : ℕ → Internal.Prover) (hl : ∀ i, PRel (last' (leaf i)) (last i)) (a i : ℕ) :
    PRel («Tactics.byChildren» (encGlobals G) short' last' (leaf a) (leaf i))
      (Tactics.byChildren G short last a i) := by
  simp only [«Tactics.byChildren», template, iter_leaf, Tactics.byChildren]
  revert i
  exact Nat.rec hl (fun a ih i ↦ by
    rw [Nat.repeat]
    exact byListSplit_eq G 0 i _ _ _ _ hs (ih 0)) a

/-- The mirror's cases of the children of a constructor of a fixed number of fields, at related
rules and a related prover. -/
theorem byFixed_eq (G : Internal.Globals) (E : Array Internal.Entry) (n o lb : ℕ)
    (rs' : List Tree) (rs : List NormRule) (hrs : List.Forall₂ RRel rs' rs)
    (rsS' : List Tree) (rsS : List NormRule) (hrsS : List.Forall₂ RRel rsS' rsS) (a e : ℕ)
    (p' : List Tree → List Tree → Tree → Tree → Tree) (p : Internal.Prover) (hp : PRel p' p)
    (i : ℕ) :
    PRel («Tactics.byFixed» (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf o) (leaf lb)
        rs' rsS' (leaf a) (leaf e) p' (leaf i))
      (Tactics.byFixed G E n o lb rs rsS a e p i) := by
  simp only [«Tactics.byFixed», template, Tactics.byFixed]
  exact byChildren_eq G _ _ (refuteMember_eq G E n o lb rs' rs hrs)
    (fun j ↦ «Tactics.byListSplit» (encGlobals G) (leaf 0) j
      («Tactics.withMember» (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf o) (leaf lb)
        rs' p')
      («Tactics.refuteLonger» (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf o) (leaf lb)
        rs' rsS' (leaf e)))
    (fun j ↦ Tactics.byListSplit G 0 j (Tactics.withMember G E n o lb rs p)
      (Tactics.refuteLonger G E n o lb rs rsS e))
    (fun j ↦ byListSplit_eq G 0 j _ _ _ _ (withMember_eq G E n o lb rs' rs hrs _ _ hp)
      (refuteLonger_eq G E n o lb rs' rs hrs rsS' rsS hrsS e)) a i

/-- The mirror's cases of the children of a constructor whose last field takes the remaining
children, at related rules and a related prover. -/
theorem byRest_eq (G : Internal.Globals) (E : Array Internal.Entry) (n o lb : ℕ)
    (rs' : List Tree) (rs : List NormRule) (hrs : List.Forall₂ RRel rs' rs) (a : ℕ)
    (p' : List Tree → List Tree → Tree → Tree → Tree) (p : Internal.Prover) (hp : PRel p' p)
    (i : ℕ) :
    PRel («Tactics.byRest» (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf o) (leaf lb)
        rs' (leaf a) p' (leaf i))
      (Tactics.byRest G E n o lb rs a p i) := by
  simp only [«Tactics.byRest», template, Tactics.byRest]
  exact byChildren_eq G _ _ (refuteMember_eq G E n o lb rs' rs hrs)
    (fun _ ↦ «Tactics.withMember» (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf o)
      (leaf lb) rs' p')
    (fun _ ↦ Tactics.withMember G E n o lb rs p)
    (fun _ ↦ withMember_eq G E n o lb rs' rs hrs _ _ hp) a i

/-- The mirror's case analysis of a label to a number of bits, at provers of the labels' cases
that are related at every label and index, and a related prover. -/
theorem byLabels_eq (G : Internal.Globals)
    (p' : Tree → Tree → List Tree → List Tree → Tree → Tree → Tree)
    (p : ℕ → ℕ → Internal.Prover) (hp : ∀ l c, PRel (p' (leaf l) (leaf c)) (p l c))
    (q' : List Tree → List Tree → Tree → Tree → Tree) (q : Internal.Prover) (hq : PRel q' q)
    (d pos acc w c : ℕ) :
    PRel («Tactics.byLabels» (encGlobals G) p' q' (leaf d) (leaf pos) (leaf acc) (leaf w)
        (leaf c))
      (Tactics.byLabels G p q d pos acc w c) := by
  simp only [«Tactics.byLabels», template, iter_leaf, Tactics.byLabels]
  revert pos acc w c
  exact Nat.rec (fun _ _ _ _ ↦ hq) (fun d ih pos acc w c ↦ by
    rw [Nat.repeat]
    exact byListSplit_eq G 0 pos _ _ _ _ (hp (acc - 1) c)
      (bySplit2_eq 3 4 1 _ _ _ _ (ih 1 (acc + w) (2 * w) (c + 3))
        (ih 1 (acc + 2 * w) (2 * w) (c + 3)))) d

/-- The mirror's case analysis of a member of a datatype, at provers of the constructors' cases
that are related at every label and index, and a related prover of the other labels' cases. -/
theorem byMemberCases_eq (G : Internal.Globals) (o lb lk h i d : ℕ)
    (clause' : Tree → Tree → List Tree → List Tree → Tree → Tree → Tree)
    (clause : ℕ → ℕ → Internal.Prover)
    (hc : ∀ l c, PRel (clause' (leaf l) (leaf c)) (clause l c))
    (q' : List Tree → List Tree → Tree → Tree → Tree) (q : Internal.Prover) (hq : PRel q' q) :
    PRel («Tactics.byMemberCases» (encGlobals G) (leaf o) (leaf lb) (leaf lk) (leaf h) (leaf i)
        (leaf d) clause' q')
      (Tactics.byMemberCases G o lb lk h i d clause q) := by
  simp only [«Tactics.byMemberCases», template, Tactics.byMemberCases]
  exact byRevert_eq o lb h _ _ (byTreeSplit_eq lk i _ _
    (byLabels_eq G _ _ hc _ _ hq d 1 1 1 0))

end GebTests.Prototypes.FreeTopos.Agreement.Tactics

end
