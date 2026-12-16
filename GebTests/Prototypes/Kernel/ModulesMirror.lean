/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebTests.Prototypes.Kernel.TrieMirror
public import GebTests.Prototypes.Kernel.SExpTree
public import Geb.Prototypes.Kernel.Modules
public import GebTests.Prototypes.FreeTopos.Agreement.Reader

set_option doc.verso true

/-!
# The elaboration of modules written in Geb

The elaboration of modules written in Geb, {lit}`bootstrap/modules.geb`, in the Lean the bootstrap
compiler emits from its own source ({lit}`GebBoot`), agrees with its Lean counterpart,
{lit}`Geb/Prototypes/Kernel/Modules.lean`. This module proves the agreement of the renaming,
which rewrites a form's names to their names in the flat program: in every role and under every
list of bound names, the tree the renaming written in Geb gives an S-expression is the tree of
the S-expression {name}`Geb.Kernel.rename` gives it.

The S-expressions written in Geb are trees, an atom the node of label 1 over its characters and
a list the node of label 2 over its elements ({lit}`sexpTree`). A renamed S-expression may hold
a use of a name declared with type parameters, which no reader writes: an atom with children,
written as the node of label 3 over the name, the declaration's name and the arguments
({lit}`outTree`). The visible names and the names declared with type parameters are held in
tries, related to Lean's association lists by {lit}`VisRel` and {lit}`PolyRel`.

## Main definitions

* {lit}`Plain` — the S-expressions the agreement is proved at: atoms without children, whose
  name does not begin with the character of code 1.
* {lit}`outTree` — the tree of a renamed S-expression.
* {lit}`Agree` — the agreement of a renaming written in Geb with Lean's at an S-expression.
* {lit}`renG` — the renaming written in Geb, at the tree of an S-expression.

## Main statements

* {lit}`agree_renG` — the renaming written in Geb agrees with Lean's at every S-expression in
  {lit}`Plain`, where no name {lit}`else` is declared with type parameters.

## Implementation notes

The two restrictions of the domain are differences between the two renamings. Where Lean reads
the first element of a binder, the Geb renaming reads the first child of the binder's tree; an
atom's first child is the leaf of its first character, which reads as an atom where the
character's code is 1. A use of a name {lit}`else` declared
with type parameters is taken for the keyword by Lean's conditional chain and not by Geb's,
which compares only atoms without children.

## Tags

modules, renaming, agreement, mirror
-/

@[expose] public section

namespace GebTests.Prototypes.Kernel.ModulesMirror

open Geb Geb.Kernel Document GebTests.Prototypes.Kernel.SerializeMirror
  GebTests.Prototypes.Kernel.TrieMirror
open Geb.Kernel.ModulesTests (sexpTree)
open Geb.FreeTopos.Internal.Encode (encOpt)
open scoped FinEnum

/-! ## Truth values -/

/-- A test on a truth value written in Geb. -/
theorem ite_ofBool {α : Type} (b : Bool) (x y : α) :
    (if (ofBool b).label ≠ 0 then x else y) = if b = true then x else y := by
  cases b <;> rfl

theorem and_ofBool (a b : Bool) :
    GebBoot.«Prelude.and» (ofBool a) (ofBool b) = ofBool (a && b) := by
  cases a <;> rfl

theorem or_ofBool (a b : Bool) :
    GebBoot.«Prelude.or» (ofBool a) (ofBool b) = ofBool (a || b) := by
  cases a <;> rfl

theorem eq_ofBool (a b : ℕ) : Const.eq (leaf a) (leaf b) = ofBool (a == b) := rfl

theorem lt_ofBool (a b : ℕ) : Const.lt (leaf a) (leaf b) = ofBool (decide (a < b)) := rfl

theorem equal_ofBool (a b : Tree) : Const.equal a b = ofBool (decide (a = b)) := rfl

/-! ## Names and S-expressions -/

theorem nameTree_injective : Function.Injective nameTree := by
  intro s t h
  have h' := congrArg RoseTree.children h
  simp only [nameTree, RoseTree.children_node] at h'
  exact List.map_injective_iff.mpr (fun a b hab ↦
    Char.toNat_inj.mp (by have := congrArg RoseTree.label hab; exact this)) h'

/-- An S-expression whose atoms have no children, as the reader writes it, and whose atoms'
names do not begin with the character of code point 1, which the renaming written in Geb, looking
for a name at the head of a binder, reads as an atom. -/
def Plain : SExp → Prop :=
  RoseTree.elim fun a rs ↦ (∀ s ∈ a, rs = [] ∧ ∀ c ∈ s.head?, c.toNat ≠ 1) ∧ ∀ r ∈ rs, r

theorem sexpTree_atom (s : Ident) : sexpTree (atom s) = mk 1 (s.map fun c ↦ leaf c.toNat) :=
  RoseTree.elim_node _ _ _

theorem children_atom' (s : Ident) :
    (sexpTree (atom s)).children = s.map fun c ↦ leaf c.toNat := by
  rw [sexpTree_atom]
  exact RoseTree.children_node _ _

theorem sexpTree_slist (cs : List SExp) : sexpTree (slist cs) = mk 2 (cs.map sexpTree) := by
  unfold sexpTree slist
  rw [RoseTree.elim_node]

theorem sexpTree_node (a : Option Ident) (cs : List SExp) :
    sexpTree (RoseTree.node a cs) = match a with
      | some s => mk 1 (s.map fun c ↦ leaf c.toNat)
      | none => mk 2 (cs.map sexpTree) := by
  unfold sexpTree
  rw [RoseTree.elim_node]
  cases a <;> rfl

theorem isAtom_sexpTree (e : SExp) :
    GebBoot.«Reader.isAtom» (sexpTree e) = ofBool e.label.isSome := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, e = RoseTree.node a cs :=
    ⟨e.label, e.children, (RoseTree.node_label_children e).symm⟩
  rw [sexpTree_node]
  cases a <;> rfl

theorem isList_sexpTree (e : SExp) :
    GebBoot.«Reader.isList» (sexpTree e) = ofBool e.label.isNone := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, e = RoseTree.node a cs :=
    ⟨e.label, e.children, (RoseTree.node_label_children e).symm⟩
  rw [sexpTree_node]
  cases a <;> rfl

theorem nameOf_atom (s : Ident) : GebBoot.«Reader.nameOf» (sexpTree (atom s)) = nameTree s := by
  rw [sexpTree_atom]
  change Const.node (leaf 0) (RoseTree.node 1 _).children = _
  rw [RoseTree.children_node]
  rfl

theorem equal_nameTree (s t : Ident) :
    Const.equal (nameTree s) (nameTree t) = ofBool (decide (s = t)) := by
  rw [Const.equal]
  cases h : decide (s = t)
  · rw [decide_eq_false fun h' ↦ of_decide_eq_false h (nameTree_injective h')]
  · rw [decide_eq_true (congrArg nameTree (of_decide_eq_true h))]

theorem plain_node (a : Option Ident) (cs : List SExp) :
    Plain (RoseTree.node a cs) ↔
      (∀ s ∈ a, cs = [] ∧ ∀ c ∈ s.head?, c.toNat ≠ 1) ∧ ∀ c ∈ cs, Plain c := by
  unfold Plain
  rw [RoseTree.elim_node, List.forall_mem_map, List.map_eq_nil_iff]

/-- The tree of a renamed S-expression: {name}`sexpTree`'s, save that an atom with children, the
use of a name declared with type parameters ({name}`polyUse`), is the node of label 3 over the
name, the name of its first child and the trees of the others. -/
def outTree : SExp → Tree :=
  RoseTree.elim fun a rs ↦
    match a, rs with
    | some s, [] => mk 1 (s.map fun c ↦ leaf c.toNat)
    | some s, r :: rs => mk 3 (nameTree s :: mk 0 r.children :: rs)
    | none, rs => mk 2 rs

theorem label_slist (cs : List SExp) : (slist cs).label = none := rfl

theorem label_atom (s : Ident) : (atom s).label = some s := rfl

theorem plain_slist {cs : List SExp} (hcs : ∀ c ∈ cs, Plain c) : Plain (slist cs) :=
  (plain_node none cs).mpr ⟨(fun _ h ↦ nomatch h), hcs⟩

theorem outTree_atom (s : Ident) : outTree (atom s) = sexpTree (atom s) := by
  rw [sexpTree_atom]
  unfold outTree atom
  rw [RoseTree.elim_node]
  rfl

theorem outTree_slist (cs : List SExp) : outTree (slist cs) = mk 2 (cs.map outTree) := by
  unfold outTree slist
  rw [RoseTree.elim_node]

theorem outTree_polyUse (s : Ident) (ref : PolyRef) (args : List SExp) :
    outTree (polyUse s ref args) =
      mk 3 (nameTree s :: nameTree ref.principal :: args.map outTree) := by
  unfold outTree polyUse
  rw [RoseTree.elim_node, List.map_cons]
  change mk 3 (nameTree s :: mk 0 (outTree (atom ref.principal)).children :: _) = _
  rw [outTree_atom, children_atom']
  rfl

theorem outTree_plain : ∀ e : SExp, Plain e → outTree e = sexpTree e :=
  RoseTree.ind fun a cs ih h ↦ by
    rw [plain_node] at h
    cases a with
    | none =>
      rw [← slist, outTree_slist, sexpTree_slist]
      exact congrArg (mk 2) (List.map_congr_left fun c hc ↦ ih c hc (h.2 c hc))
    | some s =>
      rw [(h.1 s rfl).1, ← atom, outTree_atom]

/-! ## Optional trees -/

theorem isSome_encOpt (o : Option Tree) :
    GebBoot.«Prelude.isSome» (encOpt o) = ofBool o.isSome := by
  cases o <;> rfl

theorem get_encOpt (t : Tree) : GebBoot.«Prelude.get» (encOpt (some t)) = t := by
  change Const.child (RoseTree.node 1 [t]) (leaf 0) = t
  rw [child_eq, RoseTree.children_node]
  rfl

theorem some_encOpt (t : Tree) : GebBoot.«Prelude.some» t = encOpt (some t) := rfl

theorem none_encOpt : GebBoot.«Prelude.none» = encOpt none := rfl

/-! ## Visible names -/

/-- A trie holds the visible names of a block: each name has the value of the name it denotes. -/
def VisRel (vis : Tree) (V : Visible) : Prop :=
  ∀ s, GebBoot.«Trie.find» (nameTree s) vis = encOpt ((V.lookup s).map nameTree)

theorem hasDot_eq (s : Ident) :
    GebBoot.«Modules.hasDot» (nameTree s) = ofBool (s.contains '.') := by
  change (Const.children (nameTree s)).foldr (fun x r ↦ GebBoot.«Prelude.or»
    (Const.eq x (leaf 46)) r) (leaf 0) = _
  rw [Const.children, nameTree, RoseTree.children_node]
  refine List.rec rfl (fun c cs ih ↦ ?_) s
  rw [List.map_cons, List.foldr_cons, ih, eq_ofBool, or_ofBool, List.contains_cons]
  congr 2
  cases h : '.' == c
  · have : '.' ≠ c := fun e ↦ by rw [e, beq_self_eq_true] at h; cases h
    have : c.toNat ≠ 46 := fun e ↦ this (Char.toNat_inj.mp e.symm)
    exact beq_false_of_ne this
  · rw [beq_iff_eq] at h
    rw [← h]
    rfl

theorem flatName_eq {vis : Tree} {V : Visible} (hV : VisRel vis V) (s : Ident) :
    GebBoot.«Modules.flatName» vis (nameTree s) = nameTree (flat V s) := by
  change (if (GebBoot.«Prelude.isSome» (GebBoot.«Trie.find» (nameTree s) vis)).label ≠ 0 then _
    else _) = _
  rw [hV, flat]
  cases V.lookup s with
  | some f => exact get_encOpt _
  | none =>
    change (if (GebBoot.«Modules.hasDot» (nameTree s)).label ≠ 0 then _ else _) = _
    rw [hasDot_eq, ite_ofBool]
    split <;> rfl

/-! ## The reader's functions -/

theorem numeral_bridge : GebBoot.«Reader.numeral» = GebMirror.Metalogic.«Reader.numeral» := rfl

theorem indexOf_bridge : GebBoot.«Reader.indexOf» = GebMirror.Metalogic.«Reader.indexOf» := rfl

theorem binders_bridge : GebBoot.«Reader.binders» = GebMirror.Metalogic.«Reader.binders» := rfl

/-! ## Keywords -/

theorem isKw_node (a : Option Ident) (cs : List SExp) (k : String) :
    isKw (RoseTree.node a cs) k = a.any fun x ↦ decide (x = k.toList) := by
  unfold isKw
  rw [RoseTree.label_node]

theorem nameOf_node (s : Ident) (cs : List SExp) :
    GebBoot.«Reader.nameOf» (sexpTree (RoseTree.node (some s) cs)) = nameTree s := by
  rw [sexpTree_node]
  change Const.node (leaf 0) (RoseTree.node 1 _).children = _
  rw [RoseTree.children_node]
  rfl

/-- {lit}`named` tests an atom against a keyword written as a name. -/
theorem named_eq (e : SExp) (k : String) :
    GebBoot.«Reader.named» (sexpTree e) (nameTree k.toList) = ofBool (isKw e k) := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, e = RoseTree.node a cs :=
    ⟨e.label, e.children, (RoseTree.node_label_children e).symm⟩
  change (if (GebBoot.«Reader.isAtom» _).label ≠ 0 then _ else _) = _
  rw [isAtom_sexpTree, ite_ofBool, isKw_node, RoseTree.label_node]
  cases a with
  | none => rfl
  | some s =>
    change Const.equal (GebBoot.«Reader.nameOf» _) _ = _
    rw [nameOf_node, equal_nameTree]
    rfl

/-! ## Bound names -/

theorem children_atom (s : Ident) :
    Const.children (sexpTree (atom s)) = s.map fun c ↦ leaf c.toNat := by
  rw [sexpTree_atom]
  exact RoseTree.children_node _ _

theorem beq_chars : ∀ a b : Ident, (a == b) = decide (a = b) := by
  intro a
  refine List.rec (fun b ↦ ?_) (fun c cs ih b ↦ ?_) a
  · cases b <;> rfl
  · rcases b with _ | ⟨d, ds⟩
    · rfl
    · change (c == d && cs == ds) = _
      rw [ih ds]
      cases h : decide (c = d)
      · have hc : c ≠ d := of_decide_eq_false h
        change (decide (c = d) && _) = _
        rw [h, decide_eq_false fun e ↦ hc (List.cons.inj e).1]
        rfl
      · have hc : c = d := of_decide_eq_true h
        subst hc
        change (decide (c = c) && _) = _
        rw [h, Bool.true_and]
        exact decide_eq_decide.mpr ⟨fun e ↦ e ▸ rfl, fun e ↦ (List.cons.inj e).2⟩

theorem isSome_indexOf (s : Ident) : ∀ bound : List Ident,
    GebBoot.«Prelude.isSome» (GebBoot.«Reader.indexOf» (nameTree s) (bound.map nameTree)) =
      ofBool (bound.contains s) :=
  List.rec rfl fun b bs ih ↦ by
    change GebBoot.«Prelude.isSome» (if (Const.equal (nameTree s) (nameTree b)).label ≠ 0 then
      GebBoot.«Prelude.some» (leaf 0) else if (GebBoot.«Prelude.isSome»
        (GebBoot.«Reader.indexOf» (nameTree s) (bs.map nameTree))).label ≠ 0 then
          GebBoot.«Prelude.some» (Const.add (GebBoot.«Prelude.get» (GebBoot.«Reader.indexOf»
            (nameTree s) (bs.map nameTree))) (leaf 1)) else GebBoot.«Prelude.none») = _
    rw [equal_nameTree, ite_ofBool, ih, ite_ofBool]
    change _ = ofBool (match s == b with | true => true | false => bs.contains s)
    rw [beq_chars]
    cases decide (s = b)
    · cases bs.contains s <;> rfl
    · rfl

theorem isLocalAtom_eq (s : Ident) (bound : List Ident) :
    GebBoot.«Modules.isLocalAtom» (sexpTree (atom s)) (bound.map nameTree) =
      ofBool (bound.contains s && (numeral? s).isNone) := by
  change GebBoot.«Prelude.and» (GebBoot.«Prelude.isSome» (GebBoot.«Reader.indexOf»
    (GebBoot.«Reader.nameOf» (sexpTree (atom s))) (bound.map nameTree)))
    (if (GebBoot.«Prelude.isSome» (GebBoot.«Reader.numeral»
      (Const.children (sexpTree (atom s))))).label ≠ 0 then leaf 0 else leaf 1) = _
  rw [nameOf_atom, children_atom, isSome_indexOf, numeral_bridge,
    show (s.map fun c ↦ leaf c.toNat) = GebTests.Prototypes.FreeTopos.Agreement.Printer.charsT s
      from rfl,
    GebTests.Prototypes.FreeTopos.Agreement.Reader.numeral_eq, isSome_encOpt, ite_ofBool]
  cases bound.contains s <;> cases numeral? s <;> rfl

/-! ## Binders and patterns -/

theorem drop_eq (n : ℕ) (xs : List Tree) : GebBoot.«Prelude.drop» (leaf n) xs = xs.drop n :=
  FreeTopos.Agreement.Base.drop_eq n xs

theorem nonEmpty_eq (xs : List Tree) : GebBoot.«Reader.nonEmpty» xs = ofBool !xs.isEmpty :=
  FreeTopos.Agreement.Printer.nonEmpty_eq xs

/-- A fold that conses the names some elements carry writes the names a partial function
selects. -/
theorem foldr_names {α : Type} (g : α → Option Ident) (e : α → Tree)
    (step : Tree → List Tree → List Tree) : ∀ L : List α,
    (∀ x ∈ L, ∀ acc, step (e x) acc = ((g x).map nameTree).toList ++ acc) →
      (L.map e).foldr step [] = (L.filterMap g).map nameTree :=
  List.rec (fun _ ↦ rfl) fun x xs ih h ↦ by
    rw [List.map_cons, List.foldr_cons, ih fun y hy ↦ h y (List.mem_cons_of_mem x hy),
      h x List.mem_cons_self, List.filterMap_cons]
    cases g x <;> rfl

theorem plain_binders (b : SExp) (hb : Plain b) : ∀ c ∈ binders b, Plain c := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, b = RoseTree.node a cs :=
    ⟨_, _, (RoseTree.node_label_children b).symm⟩
  have hcs := ((plain_node a cs).mp hb).2
  unfold binders
  rw [RoseTree.label_node, RoseTree.children_node]
  match a, cs with
  | some _, _ => exact fun c hc ↦ absurd hc List.not_mem_nil
  | none, [x, y] =>
    dsimp only
    split
    · intro c hc
      rw [List.mem_singleton] at hc
      exact hc ▸ hb
    · exact hcs
  | none, [] => exact hcs
  | none, [_] => exact hcs
  | none, _ :: _ :: _ :: _ => exact hcs

/-- The test the renaming written in Geb makes of a binder, for the name at its head. -/
theorem headName_eq (c : SExp) (hc : Plain c) (acc : List Tree) :
    (if (GebBoot.«Reader.nonEmpty» (Const.children (sexpTree c))).label ≠ 0 then
      if (GebBoot.«Reader.isAtom» (Const.child (sexpTree c) (leaf 0))).label ≠ 0 then
        GebBoot.«Reader.nameOf» (Const.child (sexpTree c) (leaf 0)) :: acc
      else acc
    else acc) = ((c.children.head?.bind (·.label)).map nameTree).toList ++ acc := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, c = RoseTree.node a cs :=
    ⟨_, _, (RoseTree.node_label_children c).symm⟩
  rw [plain_node] at hc
  rw [nonEmpty_eq, ite_ofBool, RoseTree.children_node]
  cases a with
  | some s =>
    rw [(hc.1 s rfl).1, ← atom, children_atom]
    rcases s with _ | ⟨ch, s⟩
    · rfl
    · have h1 : ch.toNat ≠ 1 := (hc.1 _ rfl).2 ch rfl
      rw [child_eq, children_atom']
      change (if (GebBoot.«Reader.isAtom» (leaf ch.toNat)).label ≠ 0 then _ else _) = _
      rw [show GebBoot.«Reader.isAtom» (leaf ch.toNat) = ofBool (ch.toNat == 1) from rfl,
        ite_ofBool, beq_false_of_ne h1]
      rfl
  | none =>
    rw [← slist, sexpTree_slist]
    rcases cs with _ | ⟨d, ds⟩
    · rfl
    · rw [Const.children, RoseTree.children_node, child_eq, RoseTree.children_node]
      change (if (GebBoot.«Reader.isAtom» (sexpTree d)).label ≠ 0 then _ else _) = _
      rw [isAtom_sexpTree, ite_ofBool]
      obtain ⟨b, ds', rfl⟩ : ∃ b ds', d = RoseTree.node b ds' :=
        ⟨_, _, (RoseTree.node_label_children d).symm⟩
      cases b with
      | none => rfl
      | some s =>
        change GebBoot.«Reader.nameOf» (sexpTree (RoseTree.node (some s) ds')) :: acc = _
        rw [nameOf_node]
        rfl

theorem boundBy_eq (b : SExp) (hb : Plain b) :
    GebBoot.«Modules.boundBy» (sexpTree b) = (boundBy b).map nameTree := by
  unfold GebBoot.«Modules.boundBy»
  rw [binders_bridge, FreeTopos.Agreement.Reader.binders_eq,
    FreeTopos.Agreement.Base.foldr_eq]
  exact foldr_names _ _ _ _ fun c hc acc ↦ headName_eq c (plain_binders b hb c hc) acc

/-- The test the renaming written in Geb makes of an element of a pattern, for a variable. -/
theorem patternVar_eq (x : SExp) (hx : Plain x) (acc : List Tree) :
    (if (GebBoot.«Prelude.and» (GebBoot.«Reader.isAtom» (sexpTree x))
      (if (GebBoot.«Prelude.or» (GebBoot.«Reader.named» (sexpTree x) (mk 0 [leaf 38]))
        (GebBoot.«Reader.named» (sexpTree x) (mk 0 [leaf 95]))).label ≠ 0 then leaf 0
        else leaf 1)).label ≠ 0 then GebBoot.«Reader.nameOf» (sexpTree x) :: acc else acc) =
      (((x.label.filter fun s ↦ s != ['&'] && s != ['_'])).map nameTree).toList ++ acc := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, x = RoseTree.node a cs :=
    ⟨_, _, (RoseTree.node_label_children x).symm⟩
  rw [isAtom_sexpTree, show mk 0 [leaf 38] = nameTree "&".toList from rfl,
    show mk 0 [leaf 95] = nameTree "_".toList from rfl, named_eq, named_eq, or_ofBool, ite_ofBool,
    RoseTree.label_node]
  cases a with
  | none => rfl
  | some s =>
    rw [isKw_node, isKw_node, nameOf_node]
    change (if (GebBoot.«Prelude.and» (ofBool true) (if (decide (s = ['&']) || decide (s = ['_']))
      = true then leaf 0 else leaf 1)).label ≠ 0 then _ else _) = _
    rw [Option.filter_some]
    change _ = (Option.map nameTree (if (!(s == ['&']) && !(s == ['_'])) = true then some s
      else none)).toList ++ acc
    rw [beq_chars, beq_chars]
    cases decide (s = ['&']) <;> cases decide (s = ['_']) <;> rfl

theorem patternVars_eq (n : ℕ) (ps : List SExp) (hp : ∀ c ∈ ps, Plain c) :
    GebBoot.«Modules.patternVars» (leaf n) (sexpTree (slist ps)) =
      (patternVars (slist ps) n).map nameTree := by
  unfold GebBoot.«Modules.patternVars» patternVars
  rw [sexpTree_slist, Const.children, RoseTree.children_node,
    show Const.add (leaf 1) (leaf n) = leaf (1 + n) from rfl, drop_eq, ← List.map_drop,
    FreeTopos.Agreement.Base.foldr_eq, slist, RoseTree.children_node, List.filter_filterMap]
  exact foldr_names _ _ _ _ fun x hx acc ↦ patternVar_eq x (hp x (List.mem_of_mem_drop hx)) acc

theorem localAtom_eq (x : SExp) (hx : Plain x) :
    GebBoot.«Modules.localAtom» (sexpTree x) = outTree (localAtom x) := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, x = RoseTree.node a cs :=
    ⟨_, _, (RoseTree.node_label_children x).symm⟩
  unfold GebBoot.«Modules.localAtom»
  rw [isAtom_sexpTree, ite_ofBool]
  cases a with
  | none =>
    change _ = outTree (RoseTree.node none cs)
    rw [outTree_plain _ hx]
    rfl
  | some s =>
    rw [(((plain_node _ _).mp hx).1 s rfl).1, ← atom, children_atom]
    change _ = outTree (atom ('%' :: '%' :: s))
    rw [outTree_atom, sexpTree_atom, FreeTopos.Agreement.Base.node_leaf]
    rfl

/-! ## Roles and the names declared with type parameters -/

/-- The number the renaming written in Geb takes for a role. -/
def roleNum : Role → ℕ
  | .term => 0
  | .type => 1
  | .clause => 2
  | .binders => 3
  | .datum => 4
  | .letBinding => 5
  | .letBindings => 6
  | .condClause => 7
  | .pattern => 8

/-- A trie holds the names declared with type parameters: each name has an entry, whose first
child is the number of the parameters and whose second is the declaration's name. -/
structure PolyRel (pl : Tree) (P : Polys) : Prop where
  /-- A name has an entry exactly where it is declared with type parameters. -/
  isSome : ∀ s, GebBoot.«Prelude.isSome» (GebBoot.«Modules.polyAt» pl (nameTree s)) =
    ofBool (P.lookup s).isSome
  /-- The entry of a name declared with type parameters. -/
  entry : ∀ s ref, P.lookup s = some ref →
    Const.child (GebBoot.«Prelude.get» (GebBoot.«Modules.polyAt» pl (nameTree s))) (leaf 0) =
      leaf ref.arity ∧
    Const.child (GebBoot.«Prelude.get» (GebBoot.«Modules.polyAt» pl (nameTree s))) (leaf 1) =
      nameTree ref.principal

theorem polyOf_atom (vis pl : Tree) (s : Ident) :
    GebBoot.«Modules.polyOf» vis pl (sexpTree (atom s)) =
      GebBoot.«Modules.polyAt» pl (GebBoot.«Modules.flatName» vis (nameTree s)) := by
  unfold GebBoot.«Modules.polyOf» GebBoot.«Modules.polyAt»
  rw [isAtom_sexpTree, nameOf_atom]
  split <;> rfl

theorem polyOf_list (vis pl : Tree) (cs : List SExp) :
    GebBoot.«Modules.polyOf» vis pl (sexpTree (slist cs)) = encOpt none := by
  unfold GebBoot.«Modules.polyOf»
  rw [isAtom_sexpTree]
  split <;> rfl

theorem polyUse_eq (fl : Ident) (e : Tree) (ref : PolyRef)
    (he : Const.child e (leaf 1) = nameTree ref.principal) (args : List SExp) :
    GebBoot.«Modules.polyUse» (nameTree fl) e (args.map outTree) =
      outTree (polyUse fl ref args) := by
  unfold GebBoot.«Modules.polyUse»
  rw [he, outTree_polyUse]
  rfl

theorem atomOf_eq (s : Ident) :
    GebBoot.«Modules.atomOf» (nameTree s) = outTree (atom s) := by
  unfold GebBoot.«Modules.atomOf»
  rw [outTree_atom, sexpTree_atom, FreeTopos.Agreement.Base.node_leaf, Const.children, nameTree,
    RoseTree.children_node]

theorem mkList_eq (cs : List SExp) :
    GebBoot.«Modules.mkList» (cs.map outTree) = outTree (slist cs) := by
  rw [outTree_slist]
  rfl

/-- An atom renamed where no type follows it: its use at no arguments where its name in the flat
program is declared with type parameters, and that name otherwise. -/
theorem renAtom_eq {vis pl : Tree} {V : Visible} {P : Polys} (hV : VisRel vis V)
    (hP : PolyRel pl P) (s : Ident) :
    GebBoot.«Modules.renAtom» vis pl (sexpTree (atom s)) = outTree (match P.lookup (flat V s) with
      | some ref => polyUse (flat V s) ref []
      | none => atom (flat V s)) := by
  unfold GebBoot.«Modules.renAtom»
  rw [nameOf_atom, flatName_eq hV]
  dsimp only
  rw [hP.isSome]
  cases h : P.lookup (flat V s) with
  | none => exact atomOf_eq _
  | some ref => exact polyUse_eq _ _ ref (hP.entry _ ref h).2 []

/-! ## The lists of renamings -/

theorem rkDrop_eq (n : ℕ) (rs : List (Tree → List Tree → Tree)) :
    GebBoot.«Modules.rkDrop» (leaf n) rs = rs.drop n := by
  unfold GebBoot.«Modules.rkDrop»
  rw [FreeTopos.Agreement.Base.iter_leaf]
  refine Nat.rec rfl (fun n ih ↦ ?_) n
  rw [Nat.repeat, ih, ← List.tail_drop]
  rcases rs.drop n with _ | ⟨x, xs⟩ <;> rfl

theorem rkAt_eq (rs : List (Tree → List Tree → Tree)) (i : ℕ) (r : Tree) (b : List Tree) :
    GebBoot.«Modules.rkAt» rs (leaf i) r b = (rs.getD i fun _ _ ↦ leaf 0) r b := by
  unfold GebBoot.«Modules.rkAt»
  rw [rkDrop_eq]
  rcases h : rs.drop i with _ | ⟨x, xs⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (List.drop_eq_nil_iff.mp h)]
    rfl
  · rw [List.getD_eq_getElem?_getD, show rs[i]? = (rs.drop i)[0]? by
      rw [List.getElem?_drop, Nat.add_zero], h]
    rfl

theorem rkAll_eq (rs : List (Tree → List Tree → Tree)) (r : Tree) (b : List Tree) :
    GebBoot.«Modules.rkAll» rs r b = rs.map fun f ↦ f r b := by
  unfold GebBoot.«Modules.rkAll»
  rw [FreeTopos.Agreement.Base.foldr_eq]
  exact List.rec rfl (fun f fs ih ↦ by rw [List.foldr_cons, ih, List.map_cons]) rs

theorem foldr_rkTypes (n : ℕ) : ∀ (rs : List (Tree → List Tree → Tree)) (i : ℕ),
    rs.foldr (fun (f : Tree → List Tree → Tree) (k : Tree → List Tree) (j : Tree) ↦
      if (Const.lt j (leaf n)).label ≠ 0 then f (leaf 1) [] :: k (Const.add j (leaf 1)) else [])
      (fun _ ↦ []) (leaf i) = (rs.take (n - i)).map fun f ↦ f (leaf 1) [] := by
  intro rs
  refine List.rec (fun _ ↦ by rw [List.take_nil]; rfl) (fun f fs ih i ↦ ?_) rs
  rw [List.foldr_cons, lt_ofBool, ite_ofBool]
  by_cases h : i < n
  · simp only [decide_eq_true h, ↓reduceIte]
    rw [show Const.add (leaf i) (leaf 1) = leaf (i + 1) from rfl,
      ih, show n - i = n - (i + 1) + 1 by omega, List.take_succ_cons, List.map_cons]
  · rw [decide_eq_false h, show n - i = 0 by omega, List.take_zero]
    rfl

theorem rkTypes_eq (rs : List (Tree → List Tree → Tree)) (n : ℕ) :
    GebBoot.«Modules.rkTypes» rs (leaf n) = (rs.take n).map fun f ↦ f (leaf 1) [] := by
  unfold GebBoot.«Modules.rkTypes»
  rw [FreeTopos.Agreement.Base.foldr_eq, foldr_rkTypes, Nat.sub_zero]

/-! ## The trees of renamed S-expressions -/

theorem outTree_use (s : Ident) (c : SExp) (cs : List SExp) :
    outTree (RoseTree.node (some s) (c :: cs)) =
      mk 3 (nameTree s :: mk 0 (outTree c).children :: cs.map outTree) := by
  unfold outTree
  rw [RoseTree.elim_node]
  rfl

theorem isList_outTree (e : SExp) :
    GebBoot.«Reader.isList» (outTree e) = ofBool e.label.isNone := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, e = RoseTree.node a cs :=
    ⟨_, _, (RoseTree.node_label_children e).symm⟩
  rcases a with _ | s
  · rw [← slist, outTree_slist]
    rfl
  · rcases cs with _ | ⟨c, cs⟩
    · rw [← atom, outTree_atom, sexpTree_atom]
      rfl
    · rw [outTree_use]
      rfl

theorem isAtom_outTree (e : SExp) :
    GebBoot.«Reader.isAtom» (outTree e) = ofBool (e.label.isSome && e.children.isEmpty) := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, e = RoseTree.node a cs :=
    ⟨_, _, (RoseTree.node_label_children e).symm⟩
  rw [RoseTree.children_node]
  rcases a with _ | s
  · rw [← slist, outTree_slist]
    rfl
  · rcases cs with _ | ⟨c, cs⟩
    · rw [← atom, outTree_atom, sexpTree_atom]
      rfl
    · rw [outTree_use]
      rfl

theorem children_outTree_list (cs : List SExp) :
    Const.children (outTree (slist cs)) = cs.map outTree := by
  rw [outTree_slist, Const.children, RoseTree.children_node]

theorem arity_outTree_list (cs : List SExp) :
    Const.arity (outTree (slist cs)) = leaf cs.length := by
  rw [FreeTopos.Agreement.Base.arity_eq, outTree_slist, RoseTree.children_node, List.length_map]

/-- {lit}`named` tests a renamed S-expression against a keyword, where no use of a name declared
with type parameters bears the keyword's name. -/
theorem named_outTree (e : SExp) (k : String) (h : isKw e k = true → e.children = []) :
    GebBoot.«Reader.named» (outTree e) (nameTree k.toList) = ofBool (isKw e k) := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, e = RoseTree.node a cs :=
    ⟨_, _, (RoseTree.node_label_children e).symm⟩
  rw [RoseTree.children_node] at h
  change (if (GebBoot.«Reader.isAtom» _).label ≠ 0 then _ else _) = _
  rw [isAtom_outTree, ite_ofBool, isKw_node, RoseTree.label_node, RoseTree.children_node]
  rcases a with _ | s
  · rfl
  · rcases cs with _ | ⟨c, cs⟩
    · rw [← atom, outTree_atom, ← isKw_node, ← named_eq]
      rfl
    · rw [isKw_node] at h
      change leaf 0 = ofBool (decide (s = k.toList))
      cases hs : decide (s = k.toList)
      · rfl
      · exact absurd (h hs) (List.cons_ne_nil c cs)

theorem reverse_eq (xs : List Tree) : GebBoot.«Prelude.reverse» xs = xs.reverse :=
  FreeTopos.Agreement.Base.reverse_eq xs

theorem single_eq (x : Tree) : GebBoot.«Prelude.single» x = [x] := rfl

theorem emptyTerm_eq : GebBoot.«Modules.emptyTerm» = outTree (slist []) := by
  rw [outTree_slist]
  rfl

theorem aLetM_eq : GebBoot.«Modules.aLetM» = outTree (atom ['l', 'e', 't']) := by
  rw [outTree_atom, sexpTree_atom]
  rfl

theorem aIfM_eq : GebBoot.«Modules.aIfM» = outTree (atom ['i', 'f']) := by
  rw [outTree_atom, sexpTree_atom]
  rfl

theorem kwElse_eq : GebBoot.«Modules.kwElse» = nameTree "else".toList := rfl

/-! ## Sequential bindings and guarded clauses -/

theorem letChain_eq (body : SExp) : ∀ bs : List SExp,
    (∀ b ∈ bs, ∀ x ∈ b.children.head?, x.label.isSome → x.children = []) →
      GebBoot.«Modules.letChain» (bs.map outTree) (outTree body) = outTree (letChain bs body) :=
  List.rec (fun _ ↦ rfl) fun b bs ih hbs ↦ by
    have hb := hbs b List.mem_cons_self
    unfold GebBoot.«Modules.letChain» at ih ⊢
    rw [FreeTopos.Agreement.Base.foldr_eq] at ih ⊢
    rw [List.map_cons, List.foldr_cons, ih fun b' hb' ↦ hbs b' (List.mem_cons_of_mem b hb'),
      isList_outTree]
    unfold letChain
    rw [List.foldr_cons]
    obtain ⟨a, cs, rfl⟩ : ∃ a cs, b = RoseTree.node a cs :=
      ⟨_, _, (RoseTree.node_label_children b).symm⟩
    rw [RoseTree.label_node, RoseTree.children_node]
    rcases a with _ | s
    · rw [← slist, arity_outTree_list]
      rw [RoseTree.children_node] at hb
      match cs with
      | [] => exact emptyTerm_eq
      | [_] => exact emptyTerm_eq
      | [x, A, e] =>
        rw [child_eq, children_outTree_list]
        change (if (GebBoot.«Prelude.and» (ofBool true) (GebBoot.«Prelude.and» (ofBool true)
          (GebBoot.«Reader.isAtom» (outTree x)))).label ≠ 0 then _ else _) = _
        rw [isAtom_outTree, and_ofBool, and_ofBool, ite_ofBool]
        change _ = outTree (if x.label.isSome then _ else _)
        cases hx : x.label.isSome
        · exact emptyTerm_eq
        · rw [hb x rfl hx]
          change GebBoot.«Modules.mkList» (GebBoot.«Modules.aLetM» ::
            ([x, A, e].map outTree ++ [outTree (List.foldr _ body bs)])) =
            outTree (slist [atom ['l', 'e', 't'], x, A, e, List.foldr _ body bs])
          rw [outTree_slist, aLetM_eq]
          rfl
      | [_, _] => exact emptyTerm_eq
      | _ :: _ :: _ :: _ :: _ => exact emptyTerm_eq
    · exact emptyTerm_eq

theorem condMore_none (x : Tree) : GebBoot.«Modules.condMore» x (encOpt none) = encOpt none :=
  rfl

theorem foldl_condMore_none : ∀ xs : List Tree,
    xs.foldl (fun acc x ↦ GebBoot.«Modules.condMore» x acc) (encOpt none) = encOpt none :=
  List.rec rfl fun x xs ih ↦ by rw [List.foldl_cons, condMore_none, ih]

/-- One guarded clause before a tail, as Lean nests it. -/
def condStep (tail c : SExp) : Option SExp :=
  match c.label, c.children with
  | none, [p, b] => if isKw p "else" then none else some (slist [atom ['i', 'f'], p, b, tail])
  | _, _ => none

theorem condMore_some (c tail : SExp)
    (hc : ∀ p ∈ c.children.head?, isKw p "else" = true → p.children = []) :
    GebBoot.«Modules.condMore» (outTree c) (encOpt (some (outTree tail))) =
      encOpt ((condStep tail c).map outTree) := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, c = RoseTree.node a cs :=
    ⟨_, _, (RoseTree.node_label_children c).symm⟩
  rw [RoseTree.children_node] at hc
  unfold GebBoot.«Modules.condMore» condStep
  rw [isSome_encOpt, isList_outTree, RoseTree.label_node, RoseTree.children_node]
  rcases a with _ | s
  · rw [← slist, arity_outTree_list]
    match cs with
    | [] => rfl
    | [_] => rfl
    | [p, b] =>
      rw [child_eq, children_outTree_list, kwElse_eq]
      change (if (GebBoot.«Prelude.and» (ofBool true) (GebBoot.«Prelude.and» (ofBool true)
        (ofBool true))).label ≠ 0 then
          if (GebBoot.«Reader.named» (outTree p) (nameTree "else".toList)).label ≠ 0 then _
          else _ else _) = _
      rw [named_outTree p "else" (hc p rfl), ite_ofBool]
      change _ = encOpt (Option.map outTree (if isKw p "else" = true then none
        else some (slist [atom ['i', 'f'], p, b, tail])))
      cases isKw p "else"
      · change encOpt (some (GebBoot.«Modules.mkList»
          (GebBoot.«Modules.aIfM» :: ([p, b].map outTree ++ [outTree tail])))) = _
        rw [aIfM_eq]
        change encOpt (some (GebBoot.«Modules.mkList»
          ([atom ['i', 'f'], p, b, tail].map outTree))) = _
        rw [mkList_eq]
        rfl
      · rfl
    | _ :: _ :: _ :: _ => rfl
  · rfl

/-- The guarded clauses before the last, folded from it as Lean folds them. -/
theorem foldl_condMore : ∀ (rest : List SExp) (tail : SExp),
    (∀ c ∈ rest, ∀ p ∈ c.children.head?, isKw p "else" = true → p.children = []) →
    (rest.map outTree).foldl (fun acc x ↦ GebBoot.«Modules.condMore» x acc)
        (encOpt (some (outTree tail))) = encOpt ((rest.foldlM condStep tail).map outTree) := by
  intro rest
  refine List.rec (fun _ _ ↦ rfl) (fun c rest ih tail hr ↦ ?_) rest
  rw [List.map_cons, List.foldl_cons, List.foldlM_cons, condMore_some c tail
    (hr c List.mem_cons_self)]
  cases condStep tail c with
  | none => exact foldl_condMore_none _
  | some t => exact ih t fun c' hc' ↦ hr c' (List.mem_cons_of_mem _ hc')

theorem condChain_eq (cs : List SExp)
    (hcs : ∀ c ∈ cs, ∀ p ∈ c.children.head?, isKw p "else" = true → p.children = []) :
    GebBoot.«Modules.condChain» (cs.map outTree) = outTree (condChain cs) := by
  unfold GebBoot.«Modules.condChain» condChain
  rw [reverse_eq, ← List.map_reverse]
  have hr : ∀ c ∈ cs.reverse, ∀ p ∈ c.children.head?, isKw p "else" = true → p.children = [] :=
    fun c hc ↦ hcs c (List.mem_reverse.mp hc)
  generalize cs.reverse = l at hr ⊢
  rcases l with _ | ⟨c, rest⟩
  · exact emptyTerm_eq
  · rw [List.map_cons, FreeTopos.Agreement.Base.lcase_cons]
    have hc := hr c List.mem_cons_self
    obtain ⟨a, ccs, rfl⟩ : ∃ a ccs, c = RoseTree.node a ccs :=
      ⟨_, _, (RoseTree.node_label_children c).symm⟩
    rw [RoseTree.children_node] at hc
    dsimp only
    rw [isList_outTree, RoseTree.label_node, RoseTree.children_node]
    rcases a with _ | s
    · rw [← slist, arity_outTree_list]
      match ccs with
      | [] => exact emptyTerm_eq
      | [_] => exact emptyTerm_eq
      | [k, body] =>
        rw [child_eq, child_eq, outTree_slist, RoseTree.children_node, kwElse_eq, reverse_eq]
        change (if (GebBoot.«Prelude.and» (ofBool true) (GebBoot.«Prelude.and» (ofBool true)
          (GebBoot.«Reader.named» (outTree k) (nameTree "else".toList)))).label ≠ 0 then
            (if (GebBoot.«Prelude.isSome» ((rest.map outTree).reverse.foldr
              GebBoot.«Modules.condMore» (encOpt (some (outTree body))))).label ≠ 0 then
              GebBoot.«Prelude.get» ((rest.map outTree).reverse.foldr
                GebBoot.«Modules.condMore» (encOpt (some (outTree body))))
            else GebBoot.«Modules.emptyTerm») else GebBoot.«Modules.emptyTerm») = _
        rw [named_outTree k "else" (hc k rfl), and_ofBool, and_ofBool, ite_ofBool,
          List.foldr_reverse,
          foldl_condMore rest body fun c' hc' ↦ hr c' (List.mem_cons_of_mem _ hc'),
          isSome_encOpt, ite_ofBool]
        change _ = outTree (if isKw k "else" = true then
          (rest.foldlM condStep body).getD (slist []) else slist [])
        cases isKw k "else"
        · exact emptyTerm_eq
        · cases rest.foldlM condStep body with
          | none => exact emptyTerm_eq
          | some t => exact get_encOpt _
      | _ :: _ :: _ :: t =>
        rw [eq_ofBool, beq_false_of_ne (by simp only [List.length_cons]; omega)]
        exact emptyTerm_eq
    · exact emptyTerm_eq

/-! ## Renaming -/

theorem rename_node (V : Visible) (P : Polys) (a : Option Ident) (cs : List SExp) (r : Role)
    (b : List Ident) :
    rename V P (RoseTree.node a cs) r b =
      renameStep V P a (cs.map fun c ↦ (c, rename V P c)) r b := by
  unfold rename
  rw [RoseTree.para_node]

/-- An S-expression bearing the name {lit}`else` has no children: it is no use of a name
declared with type parameters, which a cond chain written in Geb would not take for the
keyword. -/
def ElseFree (e : SExp) : Prop := isKw e "else" = true → e.children = []

theorem elseFree_list (cs : List SExp) : ElseFree (slist cs) := fun h ↦ nomatch h

theorem elseFree_atom (s : Ident) : ElseFree (atom s) := fun _ ↦ RoseTree.children_node _ _

theorem elseFree_plain (e : SExp) (he : Plain e) : ElseFree e := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, e = RoseTree.node a cs :=
    ⟨_, _, (RoseTree.node_label_children e).symm⟩
  rcases a with _ | s
  · exact elseFree_list cs
  · rw [(((plain_node _ _).mp he).1 s rfl).1]
    exact elseFree_atom s

theorem elseFree_polyUse {P : Polys} (hElse : P.lookup "else".toList = none) (fl : Ident)
    (ref : PolyRef) (h : P.lookup fl = some ref) (args : List SExp) :
    ElseFree (polyUse fl ref args) := fun he ↦ by
  unfold polyUse at he
  rw [isKw_node] at he
  have : fl = "else".toList := of_decide_eq_true he
  rw [this, hElse] at h
  cases h

/-- A renaming written in Geb agrees with Lean's for an S-expression, in every role and under
every list of bound names, sequential bindings being a list; and the renamed term, and the
parts of the renamed conditional clause, bear the name {lit}`else` only without children. -/
def Agree (V : Visible) (P : Polys) (f : Tree → List Tree → Tree) (c : SExp) : Prop :=
  (∀ r b, (r = .letBindings → c.label = none) →
    f (leaf (roleNum r)) (b.map nameTree) = outTree (rename V P c r b)) ∧
  (∀ b, ElseFree (rename V P c .term b)) ∧
  ∀ b, ∀ x ∈ (rename V P c .condClause b).children, ElseFree x

theorem renStep_datum (vis pl : Tree) (V : Visible) (P : Polys) (cs : List SExp)
    (hcs : ∀ c ∈ cs, Plain c) (rs : List (Tree → List Tree → Tree)) (b : List Tree)
    (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist cs)) rs (leaf 4) b =
      outTree (renameStep V P none (cs.map fun c ↦ (c, rename V P c)) .datum bound) := by
  unfold GebBoot.«Modules.renStep»
  simp only [eq_ofBool, lt_ofBool, ite_ofBool, Nat.reduceBEq, Nat.reduceLT, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  change _ = outTree (slist ((cs.map fun c ↦ (c, rename V P c)).map Prod.fst))
  rw [List.map_map, Function.comp_def, List.map_id', outTree_plain (slist cs) (plain_slist hcs)]

theorem isAtom_slist (cs : List SExp) :
    GebBoot.«Reader.isAtom» (sexpTree (slist cs)) = ofBool false := by
  rw [isAtom_sexpTree]
  rfl

theorem succ_beq_zero (n : ℕ) : (n + 1 == 0) = false := rfl

theorem children_slist (cs : List SExp) :
    Const.children (sexpTree (slist cs)) = cs.map sexpTree := by
  rw [sexpTree_slist, Const.children, RoseTree.children_node]

theorem arity_slist (cs : List SExp) :
    Const.arity (sexpTree (slist cs)) = leaf cs.length := by
  rw [FreeTopos.Agreement.Base.arity_eq, sexpTree_slist, RoseTree.children_node, List.length_map]

theorem at_eq (xs : List Tree) (i : ℕ) : GebBoot.«Prelude.at» xs (leaf i) = xs.getD i (leaf 0) :=
  FreeTopos.Agreement.Base.at_eq xs i

theorem rkAll_agree {V : Visible} {P : Polys} (G : SExp → Tree → List Tree → Tree)
    (cs : List SExp) (hG : ∀ c ∈ cs, Agree V P (G c) c) (r : Role) (hr : r ≠ .letBindings)
    (n : ℕ) (hn : roleNum r = n) (b : List Ident) (b' : List Tree) (hb : b.map nameTree = b') :
    GebBoot.«Modules.rkAll» (cs.map G) (leaf n) b' =
      (cs.map fun c ↦ rename V P c r b).map outTree := by
  rw [← hn, ← hb, rkAll_eq, List.map_map, List.map_map]
  exact List.map_congr_left fun c hc ↦ (hG c hc).1 r b fun h ↦ absurd h hr

theorem rkAt_agree {V : Visible} {P : Polys} (G : SExp → Tree → List Tree → Tree)
    (cs : List SExp) (hG : ∀ c ∈ cs, Agree V P (G c) c) (i : ℕ) (c : SExp) (hc : cs[i]? = some c)
    (r : Role) (hr : r = .letBindings → c.label = none) (n : ℕ) (hn : roleNum r = n)
    (b : List Ident) (b' : List Tree) (hb : b.map nameTree = b') :
    GebBoot.«Modules.rkAt» (cs.map G) (leaf i) (leaf n) b' = outTree (rename V P c r b) := by
  rw [← hn, ← hb, rkAt_eq, List.getD_eq_getElem?_getD, List.getElem?_map, hc]
  exact (hG c (List.mem_of_getElem? hc)).1 r b hr

theorem renStep_type {vis pl : Tree} {V : Visible} {P : Polys} (hV : VisRel vis V)
    (hP : PolyRel pl P) (cs : List SExp) (hcs : ∀ c ∈ cs, Plain c)
    (G : SExp → Tree → List Tree → Tree) (hG : ∀ c ∈ cs, Agree V P (G c) c) (b : List Tree)
    (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist cs)) (cs.map G) (leaf 1) b =
      outTree (renameStep V P none (cs.map fun c ↦ (c, rename V P c)) .type bound) := by
  unfold GebBoot.«Modules.renStep»
  simp only [eq_ofBool, lt_ofBool, ite_ofBool, Nat.reduceBEq, Nat.reduceLT, decide_false,
    Bool.false_eq_true, ↓reduceIte, isAtom_slist, arity_slist, children_slist]
  rcases cs with _ | ⟨h, rest⟩
  · rfl
  · have hh : Plain h := hcs h List.mem_cons_self
    simp only [List.length_cons, succ_beq_zero, Bool.false_eq_true, ↓reduceIte, List.map_cons,
      at_eq, List.getD_cons_zero]
    obtain ⟨a, hs, rfl⟩ : ∃ a hs, h = RoseTree.node a hs :=
      ⟨_, _, (RoseTree.node_label_children h).symm⟩
    rcases a with _ | s
    · rw [← slist, polyOf_list, isSome_encOpt, ite_ofBool, ← List.map_cons,
        rkAll_agree G (slist hs :: rest) hG .type nofun 1 rfl [] [] rfl, mkList_eq]
      change _ = outTree (slist (((slist hs :: rest).map fun c ↦ (c, rename V P c)).map
        (·.2 .type [])))
      rw [List.map_map]
      rfl
    · obtain rfl : hs = [] := (((plain_node _ _).mp hh).1 s rfl).1
      rw [← atom, polyOf_atom, flatName_eq hV, hP.isSome, ite_ofBool]
      change _ = outTree (match (P.lookup (flat V s)).map fun ref ↦ (flat V s, ref) with
        | some (fl, ref) => polyUse fl ref ((rest.map fun c ↦ (c, rename V P c)).map (·.2 .type []))
        | none => slist (((atom s :: rest).map fun c ↦ (c, rename V P c)).map (·.2 .type [])))
      cases hl : P.lookup (flat V s) with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rw [← List.map_cons, rkAll_agree G (atom s :: rest) hG .type nofun 1 rfl [] [] rfl,
          mkList_eq]
        simp only [Option.map_none, List.map_map]
        rfl
      | some ref =>
        simp only [Option.isSome_some, ↓reduceIte]
        rw [rkDrop_eq, List.drop_succ_cons, List.drop_zero, nameOf_atom, flatName_eq hV,
          rkAll_agree G _ (fun c hc ↦ hG c (List.mem_cons_of_mem _ hc)) .type nofun 1 rfl
            [] [] rfl, polyUse_eq _ _ ref (hP.entry _ ref hl).2]
        simp only [Option.map_some, List.map_map]
        rfl

theorem renStep_binders {vis pl : Tree} {V : Visible} {P : Polys} (cs : List SExp)
    (hcs : ∀ c ∈ cs, Plain c) (G : SExp → Tree → List Tree → Tree)
    (hG : ∀ c ∈ cs, Agree V P (G c) c) (b : List Tree) (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist cs)) (cs.map G) (leaf 3) b =
      outTree (renameStep V P none (cs.map fun c ↦ (c, rename V P c)) .binders bound) := by
  unfold GebBoot.«Modules.renStep»
  simp only [eq_ofBool, lt_ofBool, ite_ofBool, Nat.reduceBEq, Nat.reduceLT, decide_false,
    Bool.false_eq_true, ↓reduceIte, isAtom_slist, arity_slist, children_slist]
  rcases cs with _ | ⟨x, rest⟩
  · rfl
  · have hx : Plain x := hcs x List.mem_cons_self
    simp only [List.length_cons, succ_beq_zero, Bool.false_eq_true, ↓reduceIte, at_eq,
      List.map_cons, List.getD_cons_zero, isAtom_sexpTree, ite_ofBool]
    change _ = outTree (if x.label.isSome then slist (localAtom x ::
      ((rest.map fun c ↦ (c, rename V P c)).map (·.2 .type [])))
      else slist (((x :: rest).map fun c ↦ (c, rename V P c)).map (·.2 .binders [])))
    cases x.label.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← List.map_cons, rkAll_agree G (x :: rest) hG .binders nofun 3 rfl [] [] rfl, mkList_eq,
        List.map_map]
      rfl
    · rw [rkDrop_eq, List.drop_succ_cons, List.drop_zero, localAtom_eq x hx,
        rkAll_agree G rest (fun c hc ↦ hG c (List.mem_cons_of_mem _ hc)) .type nofun 1 rfl [] []
          rfl, ← List.map_cons, mkList_eq, List.map_map]
      rfl

/-- The variables of a pattern, renamed private where they are not {lit}`&` or {lit}`_`. -/
theorem foldr_vars : ∀ xs : List SExp, (∀ x ∈ xs, Plain x) →
    (xs.map sexpTree).foldr (fun x r ↦ (if (GebBoot.«Prelude.or»
      (GebBoot.«Reader.named» x (mk 0 [leaf 38])) (GebBoot.«Reader.named» x
        (mk 0 [leaf 95]))).label ≠ 0 then x else GebBoot.«Modules.localAtom» x) :: r) [] =
      (xs.map fun x ↦ if isKw x "&" || isKw x "_" then x else localAtom x).map outTree :=
  List.rec (fun _ ↦ rfl) fun x xs ih hxs ↦ by
    have hx := hxs x List.mem_cons_self
    rw [List.map_cons, List.foldr_cons, ih fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy),
      show mk 0 [leaf 38] = nameTree "&".toList from rfl,
      show mk 0 [leaf 95] = nameTree "_".toList from rfl, named_eq, named_eq, or_ofBool,
      ite_ofBool, List.map_cons, List.map_cons]
    cases isKw x "&" || isKw x "_"
    · change GebBoot.«Modules.localAtom» (sexpTree x) :: _ = outTree (localAtom x) :: _
      rw [localAtom_eq x hx]
    · change sexpTree x :: _ = outTree x :: _
      rw [outTree_plain x hx]

theorem rkTypes_agree {V : Visible} {P : Polys} (G : SExp → Tree → List Tree → Tree)
    (xs : List SExp) (hG : ∀ c ∈ xs, Agree V P (G c) c) (n : ℕ) :
    GebBoot.«Modules.rkTypes» (xs.map G) (leaf n) =
      ((xs.take n).map fun c ↦ rename V P c .type []).map outTree := by
  rw [rkTypes_eq, ← List.map_take, List.map_map, List.map_map]
  exact List.map_congr_left fun c hc ↦
    (hG c (List.mem_of_mem_take hc)).1 .type [] nofun

theorem renStep_pattern {vis pl : Tree} {V : Visible} {P : Polys} (hV : VisRel vis V)
    (hP : PolyRel pl P) (cs : List SExp) (hcs : ∀ c ∈ cs, Plain c)
    (G : SExp → Tree → List Tree → Tree) (hG : ∀ c ∈ cs, Agree V P (G c) c) (b : List Tree)
    (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist cs)) (cs.map G) (leaf 8) b =
      outTree (renameStep V P none (cs.map fun c ↦ (c, rename V P c)) .pattern bound) := by
  unfold GebBoot.«Modules.renStep» GebBoot.«Modules.renPattern»
  simp only [eq_ofBool, ite_ofBool, Nat.reduceBEq, ↓reduceIte, isAtom_slist,
    Bool.false_eq_true, children_slist]
  rcases cs with _ | ⟨c, xs⟩
  · rfl
  · have hc : Plain c := hcs c List.mem_cons_self
    have hxs : ∀ x ∈ xs, Plain x := fun x hx ↦ hcs x (List.mem_cons_of_mem _ hx)
    have hGx : ∀ x ∈ xs, Agree V P (G x) x := fun x hx ↦ hG x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, FreeTopos.Agreement.Base.lcase_cons, rkDrop_eq, List.map_cons,
      List.drop_succ_cons, List.drop_zero]
    rw [FreeTopos.Agreement.Base.foldr_eq]
    obtain ⟨a, hs, rfl⟩ : ∃ a hs, c = RoseTree.node a hs :=
      ⟨_, _, (RoseTree.node_label_children c).symm⟩
    rcases a with _ | s
    · rw [← slist, polyOf_list, isSome_encOpt]
      simp only [ite_ofBool, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [isAtom_slist, ite_ofBool, drop_eq, List.drop_zero, foldr_vars xs hxs]
      change _ = outTree (slist (atom [] :: ((xs.map fun c ↦ (c, rename V P c)).map fun x ↦
        if isKw x.1 "&" || isKw x.1 "_" then x.1 else localAtom x.1)))
      rw [outTree_slist, List.map_cons, outTree_atom, sexpTree_atom]
      simp only [Bool.false_eq_true, ↓reduceIte, FreeTopos.Agreement.Base.node_leaf, List.map_nil,
        List.map_map, Function.comp_def]
      rfl
    · obtain rfl : hs = [] := (((plain_node _ _).mp hc).1 s rfl).1
      rw [← atom, polyOf_atom, flatName_eq hV, hP.isSome]
      change _ = outTree (match (P.lookup (flat V s)).map fun ref ↦ (flat V s, ref) with
        | some (fl, ref) => slist (polyUse fl ref (((xs.map fun c ↦ (c, rename V P c)).take
            ref.arity).map (·.2 .type [])) :: (((xs.map fun c ↦ (c, rename V P c)).drop
            ref.arity).map fun x ↦ if isKw x.1 "&" || isKw x.1 "_" then x.1 else localAtom x.1))
        | none => slist (atom (flat V s) :: ((xs.map fun c ↦ (c, rename V P c)).map fun x ↦
            if isKw x.1 "&" || isKw x.1 "_" then x.1 else localAtom x.1)))
      cases hl : P.lookup (flat V s) with
      | none =>
        simp only [ite_ofBool, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rw [isAtom_sexpTree, ite_ofBool, nameOf_atom, flatName_eq hV, atomOf_eq, drop_eq,
          List.drop_zero, foldr_vars xs hxs]
        simp only [label_atom, Option.isSome_some, ↓reduceIte, Option.map_none]
        rw [← List.map_cons, mkList_eq]
        simp only [List.map_map, Function.comp_def]
      | some ref =>
        simp only [ite_ofBool, Option.isSome_some, ↓reduceIte]
        rw [(hP.entry _ ref hl).1, nameOf_atom, flatName_eq hV, rkTypes_agree G xs hGx,
          polyUse_eq _ _ ref (hP.entry _ ref hl).2, drop_eq, ← List.map_drop,
          foldr_vars _ fun x hx ↦ hxs x (List.mem_of_mem_drop hx), ← List.map_cons, mkList_eq]
        simp only [Option.map_some, List.map_take, List.map_drop, List.map_map, Function.comp_def]

/-- The number of type arguments a pattern's constructor takes, as the clause renamed in Geb
reads it. -/
theorem clauseArity_eq {vis pl : Tree} {V : Visible} {P : Polys} (hV : VisRel vis V)
    (hP : PolyRel pl P) (ps : List SExp) (hps : ∀ q ∈ ps, Plain q) :
    (if (GebBoot.«Prelude.isSome» (if (GebBoot.«Reader.nonEmpty»
      (Const.children (sexpTree (slist ps)))).label ≠ 0 then
        GebBoot.«Modules.polyOf» vis pl (Const.child (sexpTree (slist ps)) (leaf 0))
      else GebBoot.«Prelude.none»)).label ≠ 0 then
      Const.child (GebBoot.«Prelude.get» (if (GebBoot.«Reader.nonEmpty»
        (Const.children (sexpTree (slist ps)))).label ≠ 0 then
          GebBoot.«Modules.polyOf» vis pl (Const.child (sexpTree (slist ps)) (leaf 0))
        else GebBoot.«Prelude.none»)) (leaf 0)
    else leaf 0) = leaf (((ps.head?.bind fun q ↦ q.label.bind fun s ↦
      (P.lookup (flat V s)).map fun ref ↦ (flat V s, ref)).map (·.2.arity)).getD 0) := by
  rw [children_slist, nonEmpty_eq]
  rcases ps with _ | ⟨q, qs⟩
  · rfl
  · simp only [List.map_cons, List.isEmpty_cons, Bool.not_false, ite_ofBool, ↓reduceIte,
      List.head?_cons, Option.bind_some]
    rw [child_eq, sexpTree_slist, RoseTree.children_node, List.map_cons]
    change (if (GebBoot.«Prelude.isSome» (GebBoot.«Modules.polyOf» vis pl (sexpTree q))).label ≠ 0
      then Const.child (GebBoot.«Prelude.get» (GebBoot.«Modules.polyOf» vis pl (sexpTree q)))
        (leaf 0) else leaf 0) = _
    obtain ⟨a, hs, rfl⟩ : ∃ a hs, q = RoseTree.node a hs :=
      ⟨_, _, (RoseTree.node_label_children q).symm⟩
    rcases a with _ | s
    · rw [← slist, polyOf_list]
      rfl
    · obtain rfl : hs = [] := (((plain_node _ _).mp (hps _ List.mem_cons_self)).1 s rfl).1
      rw [← atom, polyOf_atom, flatName_eq hV, hP.isSome, ite_ofBool, label_atom,
        Option.bind_some]
      cases hl : P.lookup (flat V s) with
      | none => rfl
      | some ref =>
        simp only [Option.isSome_some, ↓reduceIte, Option.map_some, Option.getD_some]
        exact (hP.entry _ ref hl).1

theorem orig_eq (V : Visible) (P : Polys) (cs : List SExp) :
    (cs.map fun c ↦ (c, rename V P c)).map Prod.fst = cs := by
  rw [List.map_map]
  exact List.map_id' cs

theorem renStep_clause {vis pl : Tree} {V : Visible} {P : Polys} (hV : VisRel vis V)
    (hP : PolyRel pl P) (cs : List SExp) (hcs : ∀ c ∈ cs, Plain c)
    (G : SExp → Tree → List Tree → Tree) (hG : ∀ c ∈ cs, Agree V P (G c) c)
    (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist cs)) (cs.map G) (leaf 2)
        (bound.map nameTree) =
      outTree (renameStep V P none (cs.map fun c ↦ (c, rename V P c)) .clause bound) := by
  unfold GebBoot.«Modules.renStep»
  simp only [eq_ofBool, lt_ofBool, ite_ofBool, Nat.reduceBEq, Nat.reduceLT, decide_false,
    Bool.false_eq_true, ↓reduceIte, isAtom_slist, arity_slist, children_slist]
  have horig : sexpTree (slist cs) =
      outTree (slist ((cs.map fun c ↦ (c, rename V P c)).map Prod.fst)) := by
    rw [orig_eq, outTree_plain _ (plain_slist hcs)]
  match cs, hcs, hG, horig with
  | [], _, _, horig => exact horig
  | [_], _, _, horig => exact horig
  | _ :: _ :: _ :: t, _, _, horig =>
    rw [beq_false_of_ne (by simp only [List.length_cons]; omega)]
    exact horig
  | [p, body], hcs, hG, _ =>
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceBEq,
      ↓reduceIte, at_eq, List.map_cons, List.getD_cons_zero]
    have hp : Plain p := hcs p List.mem_cons_self
    obtain ⟨a, ps, rfl⟩ : ∃ a ps, p = RoseTree.node a ps :=
      ⟨_, _, (RoseTree.node_label_children p).symm⟩
    rcases a with _ | s
    · have hps := ((plain_node _ _).mp hp).2
      rw [← slist, isAtom_slist, ite_ofBool]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [clauseArity_eq hV hP ps hps, patternVars_eq _ ps hps, append_eq, ← List.map_append,
        ← List.map_cons, ← List.map_cons, rkAt_agree G [slist ps, body] hG 0 (slist ps) rfl
          .pattern nofun 8 rfl [] [] rfl,
        rkAt_agree G [slist ps, body] hG 1 body rfl .term nofun 0 rfl _ _ rfl, single_eq,
        ← List.map_singleton, ← List.map_cons, mkList_eq]
      change _ = outTree (slist [rename V P (slist ps) .pattern [], rename V P body .term
        (patternVars (RoseTree.node none ps) (((RoseTree.node none ps).children.head?.bind
          fun q ↦ q.label.bind fun s ↦ (P.lookup (flat V s)).map fun ref ↦ (flat V s, ref)).map
            (·.2.arity) |>.getD 0) ++ bound)])
      rw [RoseTree.children_node]
      rfl
    · obtain rfl : ps = [] := (((plain_node _ _).mp hp).1 s rfl).1
      rw [← atom, isAtom_sexpTree, ite_ofBool, label_atom]
      simp only [Option.isSome_some, ↓reduceIte]
      rw [← List.map_cons, ← List.map_cons, rkAt_agree G [atom s, body] hG 1 body rfl .term nofun
        0 rfl _ _ rfl, single_eq, ← outTree_atom, ← List.map_singleton, ← List.map_cons,
        mkList_eq]
      rfl

/-! ## Sequential bindings and conditional clauses renamed -/

theorem and_ite {α : Type} (x y : Tree) (p q : α) :
    (if (GebBoot.«Prelude.and» x y).label ≠ 0 then p else q) =
      if x.label ≠ 0 then (if y.label ≠ 0 then p else q) else q := by
  change (if (if x.label ≠ 0 then y else leaf 0).label ≠ 0 then p else q) = _
  split <;> rfl

theorem rename_datum (V : Visible) (P : Polys) (c : SExp) (b : List Ident) :
    rename V P c .datum b = c := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, c = RoseTree.node a cs :=
    ⟨_, _, (RoseTree.node_label_children c).symm⟩
  rw [rename_node]
  change RoseTree.node a ((cs.map fun c ↦ (c, rename V P c)).map Prod.fst) = _
  rw [orig_eq]

theorem renStep_letBinding {vis pl : Tree} {V : Visible} {P : Polys} (cs : List SExp)
    (hcs : ∀ c ∈ cs, Plain c) (G : SExp → Tree → List Tree → Tree)
    (hG : ∀ c ∈ cs, Agree V P (G c) c) (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist cs)) (cs.map G) (leaf 5)
        (bound.map nameTree) =
      outTree (renameStep V P none (cs.map fun c ↦ (c, rename V P c)) .letBinding bound) := by
  unfold GebBoot.«Modules.renStep» GebBoot.«Modules.renChainRole»
  simp only [eq_ofBool, lt_ofBool, ite_ofBool, Nat.reduceBEq, Nat.reduceLT, decide_true,
    Bool.false_eq_true, ↓reduceIte, isList_sexpTree, arity_slist, and_ite, label_slist,
    Option.isNone_none]
  match cs, hcs, hG with
  | [], _, _ => exact emptyTerm_eq
  | [_], _, _ => exact emptyTerm_eq
  | [_, _], _, _ => exact emptyTerm_eq
  | _ :: _ :: _ :: _ :: t, _, _ =>
    rw [beq_false_of_ne (by simp only [List.length_cons]; omega)]
    exact emptyTerm_eq
  | [x, A, e], hcs, hG =>
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceBEq, ↓reduceIte]
    rw [child_eq, sexpTree_slist, RoseTree.children_node, List.map_cons, label_leaf,
      List.getD_cons_zero, localAtom_eq x (hcs x List.mem_cons_self), single_eq,
      rkAt_agree G [x, A, e] hG 1 A rfl .type nofun 1 rfl [] [] rfl,
      rkAt_agree G [x, A, e] hG 2 e rfl .term nofun 0 rfl _ _ rfl]
    change GebBoot.«Modules.mkList» ([localAtom x, rename V P A .type [],
      rename V P e .term bound].map outTree) = _
    rw [mkList_eq]
    rfl

theorem renStep_condClause {vis pl : Tree} {V : Visible} {P : Polys} (cs : List SExp)
    (hcs : ∀ c ∈ cs, Plain c) (G : SExp → Tree → List Tree → Tree)
    (hG : ∀ c ∈ cs, Agree V P (G c) c) (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist cs)) (cs.map G) (leaf 7)
        (bound.map nameTree) =
      outTree (renameStep V P none (cs.map fun c ↦ (c, rename V P c)) .condClause bound) := by
  unfold GebBoot.«Modules.renStep» GebBoot.«Modules.renChainRole»
  simp only [eq_ofBool, lt_ofBool, ite_ofBool, Nat.reduceBEq, Nat.reduceLT, decide_true,
    Bool.false_eq_true, ↓reduceIte, isList_sexpTree, arity_slist, and_ite, label_slist,
    Option.isNone_none]
  match cs, hcs, hG with
  | [], _, _ => exact emptyTerm_eq
  | [_], _, _ => exact emptyTerm_eq
  | _ :: _ :: _ :: t, _, _ =>
    rw [beq_false_of_ne (by simp only [List.length_cons]; omega)]
    exact emptyTerm_eq
  | [p, body], hcs, hG =>
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceBEq, ↓reduceIte]
    rw [child_eq, sexpTree_slist, RoseTree.children_node, List.map_cons, kwElse_eq]
    change GebBoot.«Modules.mkList» ((if (GebBoot.«Reader.named» (sexpTree p)
      (nameTree "else".toList)).label ≠ 0 then sexpTree p else GebBoot.«Modules.rkAt»
        ([p, body].map G) (leaf 0) (leaf 0) (bound.map nameTree)) ::
      [GebBoot.«Modules.rkAt» ([p, body].map G) (leaf 1) (leaf 0) (bound.map nameTree)]) =
      outTree (slist [if isKw p "else" then p else rename V P p .term bound,
        rename V P body .term bound])
    rw [named_eq, ite_ofBool, rkAt_agree G [p, body] hG 0 p rfl .term nofun 0 rfl _ _ rfl,
      rkAt_agree G [p, body] hG 1 body rfl .term nofun 0 rfl _ _ rfl,
      ← outTree_plain p (hcs p List.mem_cons_self)]
    cases isKw p "else"
    · exact mkList_eq [rename V P p .term bound, rename V P body .term bound]
    · exact mkList_eq [p, rename V P body .term bound]

/-- Sequential bindings renamed, each in the scope of the names the preceding bindings bind. -/
def letOuts (V : Visible) (P : Polys) (cs : List SExp) : List Ident → List SExp :=
  cs.foldr (fun c k scope ↦ rename V P c .letBinding scope ::
    k ((c.children.head?.bind (·.label)).toList ++ scope)) fun _ ↦ []

theorem foldl_letOuts (V : Visible) (P : Polys) : ∀ (cs : List SExp) (scope : List Ident)
    (acc : List SExp),
    ((cs.map fun c ↦ (c, rename V P c)).foldl (fun (st : List Ident × List SExp)
      (p : SExp × (Role → List Ident → SExp)) ↦
        ((p.1.children.head?.bind (·.label)).toList ++ st.1, p.2 .letBinding st.1 :: st.2))
      (scope, acc)).2 = (letOuts V P cs scope).reverse ++ acc := by
  intro cs
  refine List.rec (fun _ _ ↦ rfl) (fun c cs ih scope acc ↦ ?_) cs
  rw [List.map_cons, List.foldl_cons, ih]
  change _ = (rename V P c .letBinding scope ::
    letOuts V P cs ((c.children.head?.bind (·.label)).toList ++ scope)).reverse ++ acc
  rw [List.reverse_cons, List.append_assoc]
  rfl

theorem foldr_letOuts {V : Visible} {P : Polys} (G : SExp → Tree → List Tree → Tree) :
    ∀ cs : List SExp, (∀ c ∈ cs, Plain c) → (∀ c ∈ cs, Agree V P (G c) c) →
    ∀ scope : List Ident,
    (cs.map G).foldr (fun (x4 : Tree → List Tree → Tree) (x5 : List Tree → List Tree)
      (x6 : List Tree) ↦ x4 (leaf 5) x6 :: x5 (if (GebBoot.«Prelude.and»
        (GebBoot.«Reader.nonEmpty» (Const.children (x4 (leaf 4) [])))
        (GebBoot.«Reader.isAtom» (Const.child (x4 (leaf 4) []) (leaf 0)))).label ≠ 0 then
          GebBoot.«Reader.nameOf» (Const.child (x4 (leaf 4) []) (leaf 0)) :: x6 else x6))
      (fun _ ↦ []) (scope.map nameTree) = (letOuts V P cs scope).map outTree := by
  intro cs
  refine List.rec (fun _ _ _ ↦ rfl) (fun c cs ih hcs hG scope ↦ ?_) cs
  have hc := hcs c List.mem_cons_self
  have hGc := hG c List.mem_cons_self
  rw [List.map_cons, List.foldr_cons, and_ite,
    show G c (leaf 4) [] = sexpTree c from (hGc.1 .datum [] nofun).trans
      (by rw [rename_datum, outTree_plain c hc]),
    headName_eq c hc, Option.toList_map, ← List.map_append,
    ih (fun c' h ↦ hcs c' (List.mem_cons_of_mem _ h)) (fun c' h ↦ hG c' (List.mem_cons_of_mem _ h)),
    show G c (leaf 5) (scope.map nameTree) = outTree (rename V P c .letBinding scope) from
      hGc.1 .letBinding scope nofun]
  rfl

theorem renStep_letBindings {vis pl : Tree} {V : Visible} {P : Polys} (cs : List SExp)
    (hcs : ∀ c ∈ cs, Plain c) (G : SExp → Tree → List Tree → Tree)
    (hG : ∀ c ∈ cs, Agree V P (G c) c) (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist cs)) (cs.map G) (leaf 6)
        (bound.map nameTree) =
      outTree (renameStep V P none (cs.map fun c ↦ (c, rename V P c)) .letBindings bound) := by
  unfold GebBoot.«Modules.renStep» GebBoot.«Modules.renChainRole»
  simp only [eq_ofBool, lt_ofBool, ite_ofBool, Nat.reduceBEq, Nat.reduceLT, decide_true,
    Bool.false_eq_true, ↓reduceIte]
  rw [FreeTopos.Agreement.Base.foldr_eq, foldr_letOuts G cs hcs hG bound, mkList_eq]
  change _ = outTree (slist ((cs.map fun c ↦ (c, rename V P c)).foldl
    (fun (st : List Ident × List SExp) (p : SExp × (Role → List Ident → SExp)) ↦
      ((p.1.children.head?.bind (·.label)).toList ++ st.1, p.2 .letBinding st.1 :: st.2))
    (bound, [])).2.reverse)
  rw [foldl_letOuts, List.append_nil, List.reverse_reverse]
  rfl

theorem isAtom_atom (s : Ident) : GebBoot.«Reader.isAtom» (sexpTree (atom s)) = ofBool true := by
  rw [isAtom_sexpTree]
  rfl

theorem isList_atom (s : Ident) : GebBoot.«Reader.isList» (sexpTree (atom s)) = ofBool false := by
  rw [isList_sexpTree]
  rfl

theorem localAtom_atom (s : Ident) :
    GebBoot.«Modules.localAtom» (sexpTree (atom s)) = outTree (localAtom (atom s)) := by
  unfold GebBoot.«Modules.localAtom»
  rw [isAtom_atom, ite_ofBool, children_atom]
  change _ = outTree (atom ('%' :: '%' :: s))
  rw [outTree_atom, sexpTree_atom, FreeTopos.Agreement.Base.node_leaf]
  rfl

/-- An atom renamed where no type follows it, as Lean renames it. -/
theorem renAtom_rename {vis pl : Tree} {V : Visible} {P : Polys} (hV : VisRel vis V)
    (hP : PolyRel pl P) (s : Ident) :
    GebBoot.«Modules.renAtom» vis pl (sexpTree (atom s)) =
      outTree (match (P.lookup (flat V s)).map fun ref ↦ (flat V s, ref) with
        | some (fl, ref) => polyUse fl ref []
        | none => atom (flat V s)) := by
  rw [renAtom_eq hV hP]
  cases P.lookup (flat V s) <;> rfl

theorem renStep_atom {vis pl : Tree} {V : Visible} {P : Polys} (hV : VisRel vis V)
    (hP : PolyRel pl P) (s : Ident) (rks : List (Tree → List Tree → Tree)) (r : Role)
    (hr : r ≠ .letBindings) (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (atom s)) rks (leaf (roleNum r))
        (bound.map nameTree) =
      outTree (renameStep V P (some s) [] r bound) := by
  unfold GebBoot.«Modules.renStep»
  have horig : sexpTree (atom s) = outTree (atom s) := (outTree_atom s).symm
  cases r with
  | term =>
    simp only [roleNum, eq_ofBool, lt_ofBool, ite_ofBool, Nat.reduceBEq, Nat.reduceLT,
      decide_false, Bool.false_eq_true, ↓reduceIte, isAtom_atom]
    rw [isLocalAtom_eq, ite_ofBool]
    change _ = outTree (if bound.contains s && (numeral? s).isNone then atom ('%' :: '%' :: s)
      else match (P.lookup (flat V s)).map fun ref ↦ (flat V s, ref) with
        | some (fl, ref) => polyUse fl ref []
        | none => atom (flat V s))
    cases bound.contains s && (numeral? s).isNone
    · exact renAtom_rename hV hP s
    · exact localAtom_atom s
  | type =>
    simp only [roleNum, eq_ofBool, lt_ofBool, ite_ofBool, Nat.reduceBEq, Nat.reduceLT,
      decide_false, Bool.false_eq_true, ↓reduceIte, isAtom_atom]
    exact renAtom_rename hV hP s
  | clause =>
    simp only [roleNum, eq_ofBool, lt_ofBool, ite_ofBool, Nat.reduceBEq, Nat.reduceLT,
      decide_false, Bool.false_eq_true, ↓reduceIte, isAtom_atom]
    exact horig
  | binders =>
    simp only [roleNum, eq_ofBool, lt_ofBool, ite_ofBool, Nat.reduceBEq, Nat.reduceLT,
      decide_false, Bool.false_eq_true, ↓reduceIte, isAtom_atom]
    exact horig
  | datum =>
    simp only [roleNum, eq_ofBool, lt_ofBool, ite_ofBool, Nat.reduceBEq, Nat.reduceLT,
      decide_false, Bool.false_eq_true, ↓reduceIte]
    exact horig
  | pattern =>
    simp only [roleNum, eq_ofBool, ite_ofBool, Nat.reduceBEq, ↓reduceIte, isAtom_atom]
    exact horig
  | letBinding =>
    unfold GebBoot.«Modules.renChainRole»
    simp only [roleNum, eq_ofBool, lt_ofBool, ite_ofBool, Nat.reduceBEq, Nat.reduceLT,
      Bool.false_eq_true, ↓reduceIte, decide_true, and_ite, isList_atom]
    exact emptyTerm_eq
  | condClause =>
    unfold GebBoot.«Modules.renChainRole»
    simp only [roleNum, eq_ofBool, lt_ofBool, ite_ofBool, Nat.reduceBEq, Nat.reduceLT,
      Bool.false_eq_true, ↓reduceIte, decide_true, and_ite, isList_atom]
    exact emptyTerm_eq
  | letBindings => exact absurd rfl hr


/-! ## Terms renamed -/

theorem kwLetStar_eq : GebBoot.«Modules.kwLetStar» = nameTree "let*".toList := rfl

theorem kwCond_eq : GebBoot.«Modules.kwCond» = nameTree "cond".toList := rfl

theorem kwQuote_eq : GebBoot.«Reader.kwQuote» = nameTree "quote".toList := rfl

theorem kwHole_eq : GebBoot.«Reader.kwHole» = nameTree "hole".toList := rfl

theorem kwDatum_eq : GebBoot.«Datatype.kwDatum» = nameTree "datum".toList := rfl

theorem kwDecode_eq : GebBoot.«Datatype.kwDecode» = nameTree "decode".toList := rfl

theorem kwLam_eq : GebBoot.«Reader.kwLam» = nameTree "lam".toList := rfl

theorem kwLet_eq : GebBoot.«Reader.kwLet» = nameTree "let".toList := rfl

theorem kwNil_eq : GebBoot.«Reader.kwNil» = nameTree "nil".toList := rfl

theorem kwFold_eq : GebBoot.«Reader.kwFold» = nameTree "fold".toList := rfl

theorem kwPara_eq : GebBoot.«Reader.kwPara» = nameTree "para".toList := rfl

theorem kwIter_eq : GebBoot.«Reader.kwIter» = nameTree "iter".toList := rfl

theorem kwFoldr_eq : GebBoot.«Reader.kwFoldr» = nameTree "foldr".toList := rfl

theorem kwLcase_eq : GebBoot.«Reader.kwLcase» = nameTree "lcase".toList := rfl

theorem kwCase_eq : GebBoot.«Datatype.kwCase» = nameTree "case".toList := rfl

theorem kwCata_eq : GebBoot.«Datatype.kwCata» = nameTree "cata".toList := rfl

theorem isKw_atom (s : Ident) (k : String) : isKw (atom s) k = decide (s = k.toList) := rfl

theorem plain_kw (s : Ident) (h : s.head?.map Char.toNat ≠ some 1) : Plain (atom s) :=
  (plain_node _ _).mpr ⟨fun _ hs ↦ ⟨rfl, by
    cases hs
    intro c hc hc1
    rw [Option.mem_def.mp hc, Option.map_some, hc1] at h
    exact h rfl⟩, nofun⟩

theorem rkAll_drop {V : Visible} {P : Polys} (G : SExp → Tree → List Tree → Tree)
    (cs : List SExp) (hG : ∀ c ∈ cs, Agree V P (G c) c) (k : ℕ) (r : Role)
    (hr : r ≠ .letBindings) (n : ℕ) (hn : roleNum r = n) (b : List Ident) (b' : List Tree)
    (hb : b.map nameTree = b') :
    GebBoot.«Modules.rkAll» (GebBoot.«Modules.rkDrop» (leaf k) (cs.map G)) (leaf n) b' =
      ((cs.drop k).map fun c ↦ rename V P c r b).map outTree := by
  rw [rkDrop_eq, ← List.map_drop]
  exact rkAll_agree G _ (fun c hc ↦ hG c (List.mem_of_mem_drop hc)) r hr n hn b b' hb

theorem mkList_of {xs : List Tree} {cs : List SExp} (h : xs = cs.map outTree) :
    GebBoot.«Modules.mkList» xs = outTree (slist cs) :=
  h ▸ mkList_eq cs

/-- Reduces both renamings of a list whose head is a keyword to the keyword's branch. -/
local macro "ren_kw" : tactic => `(tactic| (
  unfold GebBoot.«Modules.renStep» GebBoot.«Modules.renTermList»
  simp (config := { decide := true }) only [eq_ofBool, ite_ofBool, ↓reduceIte, isAtom_slist,
    arity_slist, children_slist, at_eq, List.map_cons, List.getD_cons_zero, kwLetStar_eq,
    kwCond_eq, kwQuote_eq, kwHole_eq, kwDatum_eq, kwDecode_eq, kwLam_eq, kwLet_eq, kwNil_eq,
    kwFold_eq, kwPara_eq, kwIter_eq, kwFoldr_eq, kwLcase_eq, kwCase_eq, kwCata_eq, named_eq,
    isKw_atom, or_ofBool, List.length_cons, succ_beq_zero, lt_ofBool]
  unfold renameStep
  simp (config := { decide := true }) only [↓reduceIte, Bool.or_false, Bool.false_or]))

/-- Closes the case where both renamings leave a list headed by a keyword unchanged. -/
local macro "ren_orig" : tactic => `(tactic| first
  | exact (outTree_plain _ (by assumption)).symm
  | (rw [beq_false_of_ne (by simp only [List.length_cons]; omega)]
     simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_map, Function.comp_def,
       List.map_id']
     exact (outTree_plain _ (by assumption)).symm))

theorem letBound_eq (x : SExp) (B : List Tree) :
    (if (GebBoot.«Reader.isAtom» (sexpTree x)).label ≠ 0 then
      GebBoot.«Reader.nameOf» (sexpTree x) :: B else B) = x.label.toList.map nameTree ++ B := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, x = RoseTree.node a cs :=
    ⟨_, _, (RoseTree.node_label_children x).symm⟩
  rcases a with _ | s
  · rw [isAtom_sexpTree, ite_ofBool]
    rfl
  · rw [isAtom_sexpTree, ite_ofBool, nameOf_node]
    rfl

theorem plain_kw_slist (k : Ident) (hk : k.head?.map Char.toNat ≠ some 1) {rest : List SExp}
    (hcs : ∀ c ∈ rest, Plain c) : Plain (slist (atom k :: rest)) :=
  plain_slist fun c hc ↦ (List.mem_cons.mp hc).elim (· ▸ plain_kw k hk) (hcs c)

theorem renTerm_lam {vis pl : Tree} {V : Visible} {P : Polys} (rest : List SExp)
    (hcs : ∀ c ∈ rest, Plain c) (G : SExp → Tree → List Tree → Tree)
    (hG : ∀ c ∈ atom "lam".toList :: rest, Agree V P (G c) c) (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist (atom "lam".toList :: rest)))
        ((atom "lam".toList :: rest).map G) (leaf 0) (bound.map nameTree) =
      outTree (renameStep V P none ((atom "lam".toList :: rest).map fun c ↦ (c, rename V P c))
        .term bound) := by
  ren_kw
  have hk := plain_kw_slist "lam".toList (by decide) hcs
  match rest, hcs, hG, hk with
  | [], _, _, hk => exact (outTree_plain _ hk).symm
  | [_], _, _, hk => exact (outTree_plain _ hk).symm
  | _ :: _ :: _ :: _, _, _, hk =>
    rw [beq_false_of_ne (by simp only [List.length_cons]; omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_map, Function.comp_def,
      List.map_id']
    exact (outTree_plain _ hk).symm
  | [b, body], hcs, hG, _ =>
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceBEq, ↓reduceIte,
      List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, single_eq]
    change GebBoot.«Modules.mkList» [sexpTree (atom "lam".toList),
      GebBoot.«Modules.rkAt» ([atom "lam".toList, b, body].map G) (leaf 1) (leaf 3) [],
      GebBoot.«Modules.rkAt» ([atom "lam".toList, b, body].map G) (leaf 2) (leaf 0)
        (GebBoot.«Prelude.append» (GebBoot.«Modules.boundBy» (sexpTree b))
          (bound.map nameTree))] = _
    rw [boundBy_eq b (hcs b List.mem_cons_self), append_eq, ← List.map_append,
      rkAt_agree G _ hG 1 b rfl .binders nofun 3 rfl [] [] rfl,
      rkAt_agree G _ hG 2 body rfl .term nofun 0 rfl _ _ rfl, ← outTree_atom]
    change GebBoot.«Modules.mkList» ([atom "lam".toList, rename V P b .binders [],
      rename V P body .term (boundBy b ++ bound)].map outTree) = _
    rw [mkList_eq]

theorem renTerm_datum {vis pl : Tree} {V : Visible} {P : Polys} (rest : List SExp)
    (hcs : ∀ c ∈ rest, Plain c) (G : SExp → Tree → List Tree → Tree)
    (hG : ∀ c ∈ atom "datum".toList :: rest, Agree V P (G c) c) (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist (atom "datum".toList :: rest)))
        ((atom "datum".toList :: rest).map G) (leaf 0) (bound.map nameTree) =
      outTree (renameStep V P none ((atom "datum".toList :: rest).map fun c ↦ (c, rename V P c))
        .term bound) := by
  ren_kw
  have hk := plain_kw_slist "datum".toList (by decide) hcs
  rw [← List.map_cons (f := G)]
  match rest, hcs, hG, hk with
  | [], _, _, _ | [_], _, _, _ | _ :: _ :: _ :: _, _, _, _ => ren_orig
  | [D, d], hcs, hG, _ =>
    rw [rkAt_agree G _ hG 1 D rfl .type nofun 1 rfl [] [] rfl, ← outTree_atom]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceBEq, ↓reduceIte,
      List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, single_eq]
    refine mkList_of ?_
    simp only [List.map_cons, List.map_nil, outTree_plain d (hcs d (by simp))]

theorem renTerm_decode {vis pl : Tree} {V : Visible} {P : Polys} (rest : List SExp)
    (hcs : ∀ c ∈ rest, Plain c) (G : SExp → Tree → List Tree → Tree)
    (hG : ∀ c ∈ atom "decode".toList :: rest, Agree V P (G c) c) (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist (atom "decode".toList :: rest)))
        ((atom "decode".toList :: rest).map G) (leaf 0) (bound.map nameTree) =
      outTree (renameStep V P none ((atom "decode".toList :: rest).map fun c ↦ (c, rename V P c))
        .term bound) := by
  ren_kw
  have hk := plain_kw_slist "decode".toList (by decide) hcs
  rw [← List.map_cons (f := G)]
  match rest, hcs, hG, hk with
  | [], _, _, hk => exact (outTree_plain _ hk).symm
  | D :: xs, hcs, hG, _ =>
    rw [rkAt_agree G _ hG 1 D rfl .type nofun 1 rfl [] [] rfl,
      rkAll_drop G _ hG 2 .term nofun 0 rfl bound _ rfl, ← outTree_atom]
    simp only [List.length_cons, show 1 < xs.length + 1 + 1 by omega, decide_true, ↓reduceIte,
      List.map_cons]
    refine mkList_of ?_
    simp only [List.drop_succ_cons, List.drop_zero, List.map_cons, List.map_map,
      Function.comp_def]

theorem renTerm_let {vis pl : Tree} {V : Visible} {P : Polys} (rest : List SExp)
    (hcs : ∀ c ∈ rest, Plain c) (G : SExp → Tree → List Tree → Tree)
    (hG : ∀ c ∈ atom "let".toList :: rest, Agree V P (G c) c) (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist (atom "let".toList :: rest)))
        ((atom "let".toList :: rest).map G) (leaf 0) (bound.map nameTree) =
      outTree (renameStep V P none ((atom "let".toList :: rest).map fun c ↦ (c, rename V P c))
        .term bound) := by
  ren_kw
  have hk := plain_kw_slist "let".toList (by decide) hcs
  rw [← List.map_cons (f := G)]
  match rest, hcs, hG, hk with
  | [], _, _, _ | [_], _, _, _ | [_, _], _, _, _ | [_, _, _], _, _, _
  | _ :: _ :: _ :: _ :: _ :: _, _, _, _ => ren_orig
  | [x, A, e, body], hcs, hG, _ =>
    rw [rkAt_agree G _ hG 2 A rfl .type nofun 1 rfl [] [] rfl,
      rkAt_agree G _ hG 3 e rfl .term nofun 0 rfl bound _ rfl,
      rkAt_agree G _ hG 4 body rfl .term nofun 0 rfl (x.label.toList ++ bound) _
        (by rw [List.map_append]; exact (letBound_eq x _).symm), ← outTree_atom]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceBEq, ↓reduceIte,
      List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, single_eq,
      localAtom_eq x (hcs x (by simp))]
    exact mkList_of rfl

theorem renTerm_nil {vis pl : Tree} {V : Visible} {P : Polys} (rest : List SExp)
    (G : SExp → Tree → List Tree → Tree)
    (hG : ∀ c ∈ atom "nil".toList :: rest, Agree V P (G c) c) (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist (atom "nil".toList :: rest)))
        ((atom "nil".toList :: rest).map G) (leaf 0) (bound.map nameTree) =
      outTree (renameStep V P none ((atom "nil".toList :: rest).map fun c ↦ (c, rename V P c))
        .term bound) := by
  ren_kw
  rw [← List.map_cons (f := G), rkAll_drop G _ hG 1 .type nofun 1 rfl [] [] rfl, ← outTree_atom]
  refine mkList_of ?_
  simp only [List.drop_succ_cons, List.drop_zero, List.map_cons, List.map_map, Function.comp_def]

theorem renTerm_fold {vis pl : Tree} {V : Visible} {P : Polys} (rest : List SExp)
    (hcs : ∀ c ∈ rest, Plain c) (G : SExp → Tree → List Tree → Tree)
    (hG : ∀ c ∈ atom "fold".toList :: rest, Agree V P (G c) c) (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist (atom "fold".toList :: rest)))
        ((atom "fold".toList :: rest).map G) (leaf 0) (bound.map nameTree) =
      outTree (renameStep V P none ((atom "fold".toList :: rest).map fun c ↦ (c, rename V P c))
        .term bound) := by
  ren_kw
  have hk := plain_kw_slist "fold".toList (by decide) hcs
  rw [← List.map_cons (f := G)]
  match rest, hcs, hG, hk with
  | [], _, _, _ => ren_orig
  | A :: xs, hcs, hG, _ =>
    rw [rkAt_agree G _ hG 1 A rfl .type nofun 1 rfl [] [] rfl,
      rkAll_drop G _ hG 2 .term nofun 0 rfl bound _ rfl, ← outTree_atom]
    simp only [List.length_cons, show 1 < xs.length + 1 + 1 by omega, decide_true, ↓reduceIte,
      List.map_cons]
    refine mkList_of ?_
    simp only [List.drop_succ_cons, List.drop_zero, List.map_cons, List.map_map,
      Function.comp_def]

theorem renTerm_para {vis pl : Tree} {V : Visible} {P : Polys} (rest : List SExp)
    (hcs : ∀ c ∈ rest, Plain c) (G : SExp → Tree → List Tree → Tree)
    (hG : ∀ c ∈ atom "para".toList :: rest, Agree V P (G c) c) (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist (atom "para".toList :: rest)))
        ((atom "para".toList :: rest).map G) (leaf 0) (bound.map nameTree) =
      outTree (renameStep V P none ((atom "para".toList :: rest).map fun c ↦ (c, rename V P c))
        .term bound) := by
  ren_kw
  have hk := plain_kw_slist "para".toList (by decide) hcs
  rw [← List.map_cons (f := G)]
  match rest, hcs, hG, hk with
  | [], _, _, _ => ren_orig
  | A :: xs, hcs, hG, _ =>
    rw [rkAt_agree G _ hG 1 A rfl .type nofun 1 rfl [] [] rfl,
      rkAll_drop G _ hG 2 .term nofun 0 rfl bound _ rfl, ← outTree_atom]
    simp only [List.length_cons, show 1 < xs.length + 1 + 1 by omega, decide_true, ↓reduceIte,
      List.map_cons]
    refine mkList_of ?_
    simp only [List.drop_succ_cons, List.drop_zero, List.map_cons, List.map_map,
      Function.comp_def]

theorem renTerm_iter {vis pl : Tree} {V : Visible} {P : Polys} (rest : List SExp)
    (hcs : ∀ c ∈ rest, Plain c) (G : SExp → Tree → List Tree → Tree)
    (hG : ∀ c ∈ atom "iter".toList :: rest, Agree V P (G c) c) (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist (atom "iter".toList :: rest)))
        ((atom "iter".toList :: rest).map G) (leaf 0) (bound.map nameTree) =
      outTree (renameStep V P none ((atom "iter".toList :: rest).map fun c ↦ (c, rename V P c))
        .term bound) := by
  ren_kw
  have hk := plain_kw_slist "iter".toList (by decide) hcs
  rw [← List.map_cons (f := G)]
  match rest, hcs, hG, hk with
  | [], _, _, _ => ren_orig
  | A :: xs, hcs, hG, _ =>
    rw [rkAt_agree G _ hG 1 A rfl .type nofun 1 rfl [] [] rfl,
      rkAll_drop G _ hG 2 .term nofun 0 rfl bound _ rfl, ← outTree_atom]
    simp only [List.length_cons, show 1 < xs.length + 1 + 1 by omega, decide_true, ↓reduceIte,
      List.map_cons]
    refine mkList_of ?_
    simp only [List.drop_succ_cons, List.drop_zero, List.map_cons, List.map_map,
      Function.comp_def]

theorem renTerm_foldr {vis pl : Tree} {V : Visible} {P : Polys} (rest : List SExp)
    (hcs : ∀ c ∈ rest, Plain c) (G : SExp → Tree → List Tree → Tree)
    (hG : ∀ c ∈ atom "foldr".toList :: rest, Agree V P (G c) c) (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist (atom "foldr".toList :: rest)))
        ((atom "foldr".toList :: rest).map G) (leaf 0) (bound.map nameTree) =
      outTree (renameStep V P none ((atom "foldr".toList :: rest).map fun c ↦ (c, rename V P c))
        .term bound) := by
  ren_kw
  have hk := plain_kw_slist "foldr".toList (by decide) hcs
  rw [← List.map_cons (f := G)]
  match rest, hcs, hG, hk with
  | [], _, _, _ | [_], _, _, _ => ren_orig
  | A :: B :: xs, hcs, hG, _ =>
    rw [rkAt_agree G _ hG 1 A rfl .type nofun 1 rfl [] [] rfl,
      rkAt_agree G _ hG 2 B rfl .type nofun 1 rfl [] [] rfl,
      rkAll_drop G _ hG 3 .term nofun 0 rfl bound _ rfl, ← outTree_atom]
    simp only [List.length_cons, show 2 < xs.length + 1 + 1 + 1 by omega, decide_true,
      ↓reduceIte, List.map_cons]
    refine mkList_of ?_
    simp only [List.drop_succ_cons, List.drop_zero, List.map_cons, List.map_map,
      Function.comp_def]

theorem renTerm_lcase {vis pl : Tree} {V : Visible} {P : Polys} (rest : List SExp)
    (hcs : ∀ c ∈ rest, Plain c) (G : SExp → Tree → List Tree → Tree)
    (hG : ∀ c ∈ atom "lcase".toList :: rest, Agree V P (G c) c) (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist (atom "lcase".toList :: rest)))
        ((atom "lcase".toList :: rest).map G) (leaf 0) (bound.map nameTree) =
      outTree (renameStep V P none ((atom "lcase".toList :: rest).map fun c ↦ (c, rename V P c))
        .term bound) := by
  ren_kw
  have hk := plain_kw_slist "lcase".toList (by decide) hcs
  rw [← List.map_cons (f := G)]
  match rest, hcs, hG, hk with
  | [], _, _, _ | [_], _, _, _ => ren_orig
  | A :: B :: xs, hcs, hG, _ =>
    rw [rkAt_agree G _ hG 1 A rfl .type nofun 1 rfl [] [] rfl,
      rkAt_agree G _ hG 2 B rfl .type nofun 1 rfl [] [] rfl,
      rkAll_drop G _ hG 3 .term nofun 0 rfl bound _ rfl, ← outTree_atom]
    simp only [List.length_cons, show 2 < xs.length + 1 + 1 + 1 by omega, decide_true,
      ↓reduceIte, List.map_cons]
    refine mkList_of ?_
    simp only [List.drop_succ_cons, List.drop_zero, List.map_cons, List.map_map,
      Function.comp_def]

theorem renTerm_case {vis pl : Tree} {V : Visible} {P : Polys} (rest : List SExp)
    (hcs : ∀ c ∈ rest, Plain c) (G : SExp → Tree → List Tree → Tree)
    (hG : ∀ c ∈ atom "case".toList :: rest, Agree V P (G c) c) (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist (atom "case".toList :: rest)))
        ((atom "case".toList :: rest).map G) (leaf 0) (bound.map nameTree) =
      outTree (renameStep V P none ((atom "case".toList :: rest).map fun c ↦ (c, rename V P c))
        .term bound) := by
  ren_kw
  have hk := plain_kw_slist "case".toList (by decide) hcs
  rw [← List.map_cons (f := G)]
  match rest, hcs, hG, hk with
  | [], _, _, _ => ren_orig
  | e :: cs, hcs, hG, _ =>
    rw [rkAt_agree G _ hG 1 e rfl .term nofun 0 rfl bound _ rfl,
      rkAll_drop G _ hG 2 .clause nofun 2 rfl bound _ rfl, ← outTree_atom]
    simp only [List.length_cons, show 1 < cs.length + 1 + 1 by omega, decide_true, ↓reduceIte,
      List.map_cons]
    refine mkList_of ?_
    simp only [List.drop_succ_cons, List.drop_zero, List.map_cons, List.map_map,
      Function.comp_def]

theorem renTerm_cata {vis pl : Tree} {V : Visible} {P : Polys} (rest : List SExp)
    (hcs : ∀ c ∈ rest, Plain c) (G : SExp → Tree → List Tree → Tree)
    (hG : ∀ c ∈ atom "cata".toList :: rest, Agree V P (G c) c) (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist (atom "cata".toList :: rest)))
        ((atom "cata".toList :: rest).map G) (leaf 0) (bound.map nameTree) =
      outTree (renameStep V P none ((atom "cata".toList :: rest).map fun c ↦ (c, rename V P c))
        .term bound) := by
  ren_kw
  have hk := plain_kw_slist "cata".toList (by decide) hcs
  rw [← List.map_cons (f := G)]
  match rest, hcs, hG, hk with
  | [], _, _, _ | [_], _, _, _ | [_, _], _, _, _ => ren_orig
  | D :: R :: e :: cs, hcs, hG, _ =>
    rw [rkAt_agree G _ hG 1 D rfl .type nofun 1 rfl [] [] rfl,
      rkAt_agree G _ hG 2 R rfl .type nofun 1 rfl [] [] rfl,
      rkAt_agree G _ hG 3 e rfl .term nofun 0 rfl bound _ rfl,
      rkAll_drop G _ hG 4 .clause nofun 2 rfl bound _ rfl, ← outTree_atom]
    simp only [List.length_cons, show 3 < cs.length + 1 + 1 + 1 + 1 by omega, decide_true,
      ↓reduceIte, List.map_cons]
    refine mkList_of ?_
    simp only [List.drop_succ_cons, List.drop_zero, List.map_cons, List.map_map,
      Function.comp_def]

theorem renTerm_quote {vis pl : Tree} {V : Visible} {P : Polys} (rest : List SExp)
    (hcs : ∀ c ∈ rest, Plain c) (G : SExp → Tree → List Tree → Tree) (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist (atom "quote".toList :: rest)))
        ((atom "quote".toList :: rest).map G) (leaf 0) (bound.map nameTree) =
      outTree (renameStep V P none ((atom "quote".toList :: rest).map fun c ↦ (c, rename V P c))
        .term bound) := by
  ren_kw
  have hk := plain_kw_slist "quote".toList (by decide) hcs
  simp only [List.map_cons, List.map_map, Function.comp_def, List.map_id']
  exact (outTree_plain _ hk).symm

theorem renTerm_hole {vis pl : Tree} {V : Visible} {P : Polys} (rest : List SExp)
    (hcs : ∀ c ∈ rest, Plain c) (G : SExp → Tree → List Tree → Tree) (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist (atom "hole".toList :: rest)))
        ((atom "hole".toList :: rest).map G) (leaf 0) (bound.map nameTree) =
      outTree (renameStep V P none ((atom "hole".toList :: rest).map fun c ↦ (c, rename V P c))
        .term bound) := by
  ren_kw
  have hk := plain_kw_slist "hole".toList (by decide) hcs
  simp only [List.map_cons, List.map_map, Function.comp_def, List.map_id']
  exact (outTree_plain _ hk).symm

theorem renTerm_cond {vis pl : Tree} {V : Visible} {P : Polys} (rest : List SExp)
    (G : SExp → Tree → List Tree → Tree)
    (hG : ∀ c ∈ atom "cond".toList :: rest, Agree V P (G c) c) (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist (atom "cond".toList :: rest)))
        ((atom "cond".toList :: rest).map G) (leaf 0) (bound.map nameTree) =
      outTree (renameStep V P none ((atom "cond".toList :: rest).map fun c ↦ (c, rename V P c))
        .term bound) := by
  ren_kw
  rw [← List.map_cons (f := G), rkAll_drop G _ hG 1 .condClause nofun 7 rfl bound _ rfl,
    List.drop_one, List.tail_cons, condChain_eq _ ?h, List.map_map]
  · rfl
  · intro c hc p hp
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact (hG c' (List.mem_cons_of_mem _ hc')).2.2 bound p (List.mem_of_mem_head? hp)

theorem localAtom_noUse (x : SExp) : (localAtom x).label.isSome → (localAtom x).children = [] := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, x = RoseTree.node a cs :=
    ⟨_, _, (RoseTree.node_label_children x).symm⟩
  rcases a with _ | s
  · exact fun h ↦ nomatch h
  · exact fun _ ↦ RoseTree.children_node _ _

theorem rename_letBindings (V : Visible) (P : Polys) (cs : List SExp) (b : List Ident) :
    rename V P (slist cs) .letBindings b = slist (letOuts V P cs b) := by
  rw [slist, rename_node]
  change slist ((cs.map fun c ↦ (c, rename V P c)).foldl
    (fun (st : List Ident × List SExp) (p : SExp × (Role → List Ident → SExp)) ↦
      ((p.1.children.head?.bind (·.label)).toList ++ st.1, p.2 .letBinding st.1 :: st.2))
    (b, [])).2.reverse = _
  rw [foldl_letOuts, List.append_nil, List.reverse_reverse]

theorem letBinding_head (V : Visible) (P : Polys) (c : SExp) (scope : List Ident) :
    ∀ x ∈ (rename V P c .letBinding scope).children.head?, x.label.isSome → x.children = [] := by
  obtain ⟨a, ds, rfl⟩ : ∃ a ds, c = RoseTree.node a ds :=
    ⟨_, _, (RoseTree.node_label_children c).symm⟩
  rw [rename_node]
  dsimp only [renameStep]
  split
  · rw [slist, RoseTree.children_node]
    rintro _ hx
    cases hx
    exact localAtom_noUse _
  · rw [slist, RoseTree.children_node]
    exact nofun

theorem letOuts_heads (V : Visible) (P : Polys) : ∀ (cs : List SExp) (scope : List Ident),
    ∀ o ∈ letOuts V P cs scope, ∀ x ∈ o.children.head?, x.label.isSome → x.children = [] := by
  intro cs
  refine List.rec (fun _ _ h ↦ nomatch h) (fun c cs ih scope o ho ↦ ?_) cs
  rcases List.mem_cons.mp ho with rfl | ho
  · exact letBinding_head V P c scope
  · exact ih _ o ho

theorem renTerm_letStar {vis pl : Tree} {V : Visible} {P : Polys} (rest : List SExp)
    (hcs : ∀ c ∈ rest, Plain c) (G : SExp → Tree → List Tree → Tree)
    (hG : ∀ c ∈ atom "let*".toList :: rest, Agree V P (G c) c) (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist (atom "let*".toList :: rest)))
        ((atom "let*".toList :: rest).map G) (leaf 0) (bound.map nameTree) =
      outTree (renameStep V P none ((atom "let*".toList :: rest).map fun c ↦ (c, rename V P c))
        .term bound) := by
  ren_kw
  rw [← List.map_cons (f := G)]
  match rest, hcs, hG with
  | [], _, _ | [_], _, _ => exact emptyTerm_eq
  | _ :: _ :: _ :: _, _, _ =>
    rw [beq_false_of_ne (by simp only [List.length_cons]; omega)]
    exact emptyTerm_eq
  | [bs, body], hcs, hG =>
    have hbs := hcs bs List.mem_cons_self
    obtain ⟨a, ds, rfl⟩ : ∃ a ds, bs = RoseTree.node a ds :=
      ⟨_, _, (RoseTree.node_label_children bs).symm⟩
    rcases a with _ | s
    · rw [rkAt_agree G _ hG 1 (slist ds) rfl .letBindings (fun _ ↦ rfl) 6 rfl bound _ rfl,
        rkAt_agree G _ hG 2 body rfl .term nofun 0 rfl (boundBy (slist ds) ++ bound) _
          (by rw [List.map_append, ← boundBy_eq (slist ds) hbs, ← append_eq]; rfl),
        rename_letBindings, children_outTree_list, letChain_eq _ _ (letOuts_heads V P ds bound)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceBEq, List.map_cons,
        List.getD_cons_succ, List.getD_cons_zero, isList_sexpTree, and_ofBool, ite_ofBool]
      change outTree (letChain (letOuts V P ds bound) _) =
        outTree (letChain (rename V P (slist ds) .letBindings bound).children _)
      rw [rename_letBindings, slist.eq_1 (letOuts V P ds bound), RoseTree.children_node]
      rfl
    · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceBEq, List.map_cons,
        List.getD_cons_succ, List.getD_cons_zero, isList_sexpTree, and_ofBool, ite_ofBool]
      exact emptyTerm_eq

/-- The entry of a list's head among the names declared with type parameters, as the renaming
written in Geb computes it for a term: none where no name is declared, the head is no atom or it
is bound around the term. -/
def prOf (vis pl x : Tree) (B : List Tree) : Tree :=
  if (if (Const.arity pl).label ≠ 0 then GebBoot.«Reader.isAtom» x else leaf 0).label ≠ 0 then
    if (GebBoot.«Modules.isLocalAtom» x B).label ≠ 0 then GebBoot.«Prelude.none»
    else GebBoot.«Modules.polyOf» vis pl x
  else GebBoot.«Prelude.none»

theorem prOf_eq (vis pl x : Tree) (B : List Tree) :
    (if (if (Const.arity pl).label ≠ 0 then GebBoot.«Reader.isAtom» x else leaf 0).label ≠ 0 then
      if (GebBoot.«Modules.isLocalAtom» x B).label ≠ 0 then GebBoot.«Prelude.none»
      else GebBoot.«Modules.polyOf» vis pl x
    else GebBoot.«Prelude.none») = prOf vis pl x B := rfl

theorem prOf_list (vis pl : Tree) (ds : List SExp) (B : List Tree) :
    prOf vis pl (sexpTree (RoseTree.node none ds)) B = GebBoot.«Prelude.none» := by
  unfold prOf
  rw [isAtom_sexpTree]
  split <;> rfl

theorem prOf_local (vis pl : Tree) (s : Ident) (bound : List Ident)
    (hloc : (bound.contains s && (numeral? s).isNone) = true) :
    prOf vis pl (sexpTree (atom s)) (bound.map nameTree) = GebBoot.«Prelude.none» := by
  unfold prOf
  rw [isLocalAtom_eq, hloc]
  split <;> rfl

theorem prOf_atom {vis pl : Tree} {V : Visible} (hV : VisRel vis V) (s : Ident)
    (bound : List Ident) (hloc : (bound.contains s && (numeral? s).isNone) = false) :
    prOf vis pl (sexpTree (atom s)) (bound.map nameTree) =
      GebBoot.«Modules.polyAt» pl (nameTree (flat V s)) := by
  unfold prOf
  rw [isLocalAtom_eq, hloc, polyOf_atom, flatName_eq hV, isAtom_atom]
  unfold GebBoot.«Modules.polyAt»
  split <;> rfl

/-- The keywords that head a term form. -/
def termKeywords : List String :=
  ["let*", "cond", "quote", "hole", "datum", "decode", "lam", "let", "nil", "fold", "para", "iter",
    "foldr", "lcase", "case", "cata"]

theorem renTerm_use {vis pl : Tree} {V : Visible} {P : Polys} (hV : VisRel vis V)
    (hP : PolyRel pl P) (h : SExp) (rest : List SExp) (hh : Plain h)
    (hkw : ∀ k ∈ termKeywords, isKw h k = false) (G : SExp → Tree → List Tree → Tree)
    (hG : ∀ c ∈ h :: rest, Agree V P (G c) c) (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist (h :: rest)))
        ((h :: rest).map G) (leaf 0) (bound.map nameTree) =
      outTree (renameStep V P none ((h :: rest).map fun c ↦ (c, rename V P c)) .term bound) := by
  have k0 : isKw h "let*" = false :=
    hkw _ (List.getElem_mem (by decide : 0 < termKeywords.length))
  have k1 : isKw h "cond" = false :=
    hkw _ (List.getElem_mem (by decide : 1 < termKeywords.length))
  have k2 : isKw h "quote" = false :=
    hkw _ (List.getElem_mem (by decide : 2 < termKeywords.length))
  have k3 : isKw h "hole" = false :=
    hkw _ (List.getElem_mem (by decide : 3 < termKeywords.length))
  have k4 : isKw h "datum" = false :=
    hkw _ (List.getElem_mem (by decide : 4 < termKeywords.length))
  have k5 : isKw h "decode" = false :=
    hkw _ (List.getElem_mem (by decide : 5 < termKeywords.length))
  have k6 : isKw h "lam" = false :=
    hkw _ (List.getElem_mem (by decide : 6 < termKeywords.length))
  have k7 : isKw h "let" = false :=
    hkw _ (List.getElem_mem (by decide : 7 < termKeywords.length))
  have k8 : isKw h "nil" = false :=
    hkw _ (List.getElem_mem (by decide : 8 < termKeywords.length))
  have k9 : isKw h "fold" = false :=
    hkw _ (List.getElem_mem (by decide : 9 < termKeywords.length))
  have k10 : isKw h "para" = false :=
    hkw _ (List.getElem_mem (by decide : 10 < termKeywords.length))
  have k11 : isKw h "iter" = false :=
    hkw _ (List.getElem_mem (by decide : 11 < termKeywords.length))
  have k12 : isKw h "foldr" = false :=
    hkw _ (List.getElem_mem (by decide : 12 < termKeywords.length))
  have k13 : isKw h "lcase" = false :=
    hkw _ (List.getElem_mem (by decide : 13 < termKeywords.length))
  have k14 : isKw h "case" = false :=
    hkw _ (List.getElem_mem (by decide : 14 < termKeywords.length))
  have k15 : isKw h "cata" = false :=
    hkw _ (List.getElem_mem (by decide : 15 < termKeywords.length))
  unfold GebBoot.«Modules.renStep» GebBoot.«Modules.renTermList»
  simp only [eq_ofBool, lt_ofBool, ite_ofBool, Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true,
    decide_false, ↓reduceIte, isAtom_slist, arity_slist, children_slist, at_eq,
    List.map_cons, List.getD_cons_zero, kwLetStar_eq, kwCond_eq, kwQuote_eq, kwHole_eq,
    kwDatum_eq, kwDecode_eq, kwLam_eq, kwLet_eq, kwNil_eq, kwFold_eq, kwPara_eq, kwIter_eq,
    kwFoldr_eq, kwLcase_eq, kwCase_eq, kwCata_eq, named_eq, or_ofBool, List.length_cons,
    succ_beq_zero, Bool.or_false, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13,
    k14, k15]
  unfold renameStep
  simp only [↓reduceIte, Bool.or_false, Bool.false_eq_true, k0, k1, k2, k3, k4, k5, k6, k7, k8,
    k9, k10, k11, k12, k13, k14, k15]
  rw [prOf_eq]
  have hplain : GebBoot.«Modules.mkList» (GebBoot.«Modules.rkAll» (G h :: List.map G rest)
      (leaf 0) (bound.map nameTree)) = outTree (slist (rename V P h .term bound ::
        List.map (fun x ↦ x.2 Role.term bound) (List.map (fun c ↦ (c, rename V P c)) rest))) := by
    rw [← List.map_cons (f := G), rkAll_agree G _ hG .term nofun 0 rfl bound _ rfl, mkList_eq,
      List.map_map]
    rfl
  obtain ⟨a, ds, rfl⟩ : ∃ a ds, h = RoseTree.node a ds :=
    ⟨_, _, (RoseTree.node_label_children h).symm⟩
  rcases a with _ | s
  · rw [prOf_list, none_encOpt, isSome_encOpt, ite_ofBool]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, RoseTree.label_node,
      Option.any_none, Option.bind_none]
    exact hplain
  · obtain rfl : ds = [] := ((plain_node _ _).mp hh).1 s rfl |>.1
    rw [show RoseTree.node (some s) [] = atom s from rfl] at hplain hG ⊢
    rcases hloc : (bound.contains s && (numeral? s).isNone) with _ | _
    · rw [prOf_atom hV s bound hloc]
      simp only [label_atom, Option.any_some, hloc, Bool.false_eq_true, ↓reduceIte,
        Option.bind_some, nameOf_atom, flatName_eq hV]
      rcases hl : P.lookup (flat V s) with _ | ref
      · rw [hP.isSome, hl, ite_ofBool]
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.map_none]
        exact hplain
      · obtain ⟨h0, h1⟩ := hP.entry _ ref hl
        rw [hP.isSome, hl, ite_ofBool, h0, rkDrop_eq, List.drop_one, List.tail_cons,
          rkTypes_agree G rest (fun c hc ↦ hG c (List.mem_cons_of_mem _ hc)),
          polyUse_eq _ _ ref h1,
          show Const.add (leaf ref.arity) (leaf 1) = leaf (ref.arity + 1) from rfl, lt_ofBool,
          ite_ofBool, rkDrop_eq, List.drop_succ_cons, ← List.map_drop,
          rkAll_agree G _ (fun c hc ↦ hG c (List.mem_cons_of_mem _ (List.mem_of_mem_drop hc)))
            .term nofun 0 rfl bound _ rfl]
        simp only [Option.isSome_some, ↓reduceIte, Option.map_some, List.length_map]
        by_cases hlen : rest.length ≤ ref.arity
        · simp only [hlen, ↓reduceIte, show ¬ref.arity + 1 < rest.length + 1 by omega,
            decide_false, Bool.false_eq_true, ← List.map_take, List.map_map, Function.comp_def]
        · simp only [hlen, ↓reduceIte, show ref.arity + 1 < rest.length + 1 by omega,
            decide_true, ← List.map_take, ← List.map_drop, List.map_map, Function.comp_def]
          exact mkList_of (by simp only [List.map_cons, List.map_map, Function.comp_def])
    · rw [prOf_local vis pl s bound hloc, none_encOpt, isSome_encOpt, ite_ofBool]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, label_atom,
        Option.any_some, hloc]
      exact hplain

theorem renTerm_empty {vis pl : Tree} {V : Visible} {P : Polys}
    (rs : List (Tree → List Tree → Tree)) (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist [])) rs (leaf 0) (bound.map nameTree) =
      outTree (renameStep V P none [] .term bound) := by
  unfold GebBoot.«Modules.renStep» GebBoot.«Modules.renTermList»
  simp only [eq_ofBool, lt_ofBool, ite_ofBool, Nat.reduceBEq, Nat.reduceLT, Bool.false_eq_true,
    decide_false, ↓reduceIte, isAtom_slist, arity_slist, List.length_nil]
  exact (outTree_plain _ (plain_slist fun _ h ↦ absurd h List.not_mem_nil)).symm

theorem eq_atom_of_isKw (h : SExp) (hh : Plain h) (k : String) (hk : isKw h k = true) :
    h = atom k.toList := by
  obtain ⟨a, ds, rfl⟩ : ∃ a ds, h = RoseTree.node a ds :=
    ⟨_, _, (RoseTree.node_label_children h).symm⟩
  rcases a with _ | s
  · exact nomatch hk
  · obtain rfl : ds = [] := (((plain_node _ _).mp hh).1 s rfl).1
    obtain rfl : s = k.toList := of_decide_eq_true hk
    rfl

/-- The two renamings of a list agree for a term. -/
theorem renStep_term {vis pl : Tree} {V : Visible} {P : Polys} (hV : VisRel vis V)
    (hP : PolyRel pl P) (cs : List SExp) (hcs : ∀ c ∈ cs, Plain c)
    (G : SExp → Tree → List Tree → Tree) (hG : ∀ c ∈ cs, Agree V P (G c) c)
    (bound : List Ident) :
    GebBoot.«Modules.renStep» vis pl (sexpTree (slist cs)) (cs.map G) (leaf 0)
        (bound.map nameTree) =
      outTree (renameStep V P none (cs.map fun c ↦ (c, rename V P c)) .term bound) := by
  rcases cs with _ | ⟨h, rest⟩
  · exact renTerm_empty _ bound
  have hh := hcs h List.mem_cons_self
  replace hcs : ∀ c ∈ rest, Plain c := fun c hc ↦ hcs c (List.mem_cons_of_mem h hc)
  rcases hf : termKeywords.find? (isKw h) with _ | k
  · exact renTerm_use hV hP h rest hh
      (fun k hk ↦ Bool.not_eq_true _ ▸ List.find?_eq_none.mp hf k hk) G hG bound
  · have hmem := List.mem_of_find?_eq_some hf
    obtain rfl := eq_atom_of_isKw h hh k (List.find?_some hf)
    simp only [termKeywords, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact renTerm_letStar rest hcs G hG bound
    · exact renTerm_cond rest G hG bound
    · exact renTerm_quote rest hcs G bound
    · exact renTerm_hole rest hcs G bound
    · exact renTerm_datum rest hcs G hG bound
    · exact renTerm_decode rest hcs G hG bound
    · exact renTerm_lam rest hcs G hG bound
    · exact renTerm_let rest hcs G hG bound
    · exact renTerm_nil rest G hG bound
    · exact renTerm_fold rest hcs G hG bound
    · exact renTerm_para rest hcs G hG bound
    · exact renTerm_iter rest hcs G hG bound
    · exact renTerm_foldr rest hcs G hG bound
    · exact renTerm_lcase rest hcs G hG bound
    · exact renTerm_case rest hcs G hG bound
    · exact renTerm_cata rest hcs G hG bound


/-! ## Names in renamed terms -/

theorem elseFree_ite {c : Prop} [Decidable c] {x y : SExp} (hx : ElseFree x)
    (hy : ElseFree y) : ElseFree (if c then x else y) := by
  split
  · exact hx
  · exact hy

theorem elseFree_letChain (body : SExp) (hb : ElseFree body) :
    ∀ bs : List SExp, ElseFree (letChain bs body) :=
  List.rec hb fun b bs _ ↦ by
    simp only [letChain, List.foldr_cons]
    split
    · split
      · exact elseFree_list _
      · exact elseFree_list _
    · exact elseFree_list _

theorem elseFree_condStep (tail c t : SExp) (h : condStep tail c = some t) : ElseFree t := by
  unfold condStep at h
  split at h
  · split at h
    · cases h
    · cases h
      exact elseFree_list _
  · cases h

theorem elseFree_foldlM : ∀ (rest : List SExp) (init : SExp), ElseFree init →
    ElseFree ((rest.foldlM condStep init).getD (slist [])) := by
  intro rest
  refine List.rec (fun _ h ↦ h) (fun c rest ih init _ ↦ ?_) rest
  rw [List.foldlM_cons]
  rcases h : condStep init c with _ | t
  · exact elseFree_list _
  · exact ih t (elseFree_condStep init c t h)

theorem elseFree_condChain (cs : List SExp) (hcs : ∀ c ∈ cs, ∀ x ∈ c.children, ElseFree x) :
    ElseFree (condChain cs) := by
  unfold condChain
  have hr : ∀ c ∈ cs.reverse, ∀ x ∈ c.children, ElseFree x :=
    fun c hc ↦ hcs c (List.mem_reverse.mp hc)
  generalize cs.reverse = l at hr ⊢
  rcases l with _ | ⟨c, rest⟩
  · exact elseFree_list _
  · dsimp only
    split
    · rename_i k body _ hch
      split
      · exact elseFree_foldlM rest body
          (hr c List.mem_cons_self body (by rw [hch]; simp))
      · exact elseFree_list _
    · exact elseFree_list _

theorem elseFree_termStep {V : Visible} {P : Polys} (hElse : P.lookup "else".toList = none)
    (rs : List (SExp × (Role → List Ident → SExp)))
    (hrs : ∀ p ∈ rs, (∀ b, ElseFree (p.2 .term b)) ∧
      ∀ b, ∀ x ∈ (p.2 .condClause b).children, ElseFree x) (bound : List Ident) :
    ElseFree (renameStep V P none rs .term bound) := by
  dsimp only [renameStep]
  rcases rs with _ | ⟨⟨h, rh⟩, rest⟩
  · exact elseFree_list _
  have hrest := fun p hp ↦ hrs p (List.mem_cons_of_mem (h, rh) hp)
  dsimp only
  refine elseFree_ite (elseFree_list _) (elseFree_ite ?_ (elseFree_ite ?_ (elseFree_ite ?_
    (elseFree_ite ?_ (elseFree_ite ?_ (elseFree_ite ?_ (elseFree_ite (elseFree_list _)
      (elseFree_ite ?_ (elseFree_ite ?_ (elseFree_ite ?_ (elseFree_ite ?_ ?_)))))))))))
  iterate 4 (split <;> exact elseFree_list _)
  · split
    · split
      · exact elseFree_letChain _
          ((hrest _ (List.mem_cons_of_mem _ List.mem_cons_self)).1 _) _
      · exact elseFree_list _
    · exact elseFree_list _
  · exact elseFree_condChain _ fun c hc ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      exact (hrest p hp).2 bound
  iterate 4 (split <;> exact elseFree_list _)
  · split
    · rename_i fl ref heq
      split at heq
      · cases heq
      · obtain ⟨s, -, hs⟩ := Option.bind_eq_some_iff.mp heq
        obtain ⟨ref', hl, he⟩ := Option.map_eq_some_iff.mp hs
        cases he
        split
        · exact elseFree_polyUse hElse _ _ hl _
        · exact elseFree_list _
    · exact elseFree_list _

theorem elseFree_atomTerm {V : Visible} {P : Polys} (hElse : P.lookup "else".toList = none)
    (s : Ident) (bound : List Ident) : ElseFree (renameStep V P (some s) [] .term bound) := by
  dsimp only [renameStep]
  refine elseFree_ite (elseFree_atom _) ?_
  split
  · rename_i heq
    obtain ⟨s', -, hs⟩ := Option.bind_eq_some_iff.mp heq
    obtain ⟨ref', hl, he⟩ := Option.map_eq_some_iff.mp hs
    cases he
    exact elseFree_polyUse hElse _ _ hl _
  · exact elseFree_atom _

theorem elseFree_condClause {V : Visible} {P : Polys}
    (rs : List (SExp × (Role → List Ident → SExp)))
    (hrs : ∀ p ∈ rs, ElseFree p.1 ∧ ∀ b, ElseFree (p.2 .term b)) (bound : List Ident) :
    ∀ x ∈ (renameStep V P none rs .condClause bound).children, ElseFree x := by
  dsimp only [renameStep]
  split
  · rw [slist, RoseTree.children_node]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact elseFree_ite (hrs _ List.mem_cons_self).1 ((hrs _ List.mem_cons_self).2 _)
    · exact (hrs _ (List.mem_cons_of_mem _ List.mem_cons_self)).2 _
  · rw [slist, RoseTree.children_node]
    exact nofun

/-! ## The renaming -/

/-- The renaming written in Geb, at the tree of an S-expression. -/
def renG (vis pl : Tree) (c : SExp) : Tree → List Tree → Tree :=
  Const.para (fun u rs ↦ GebBoot.«Modules.renStep» vis pl u rs) (sexpTree c)

theorem rename_renG (vis pl : Tree) (c : SExp) (r : Tree) (b : List Tree) :
    GebBoot.«Modules.rename» vis pl (sexpTree c) r b = renG vis pl c r b := rfl

theorem renG_slist (vis pl : Tree) (cs : List SExp) :
    renG vis pl (slist cs) =
      GebBoot.«Modules.renStep» vis pl (sexpTree (slist cs)) (cs.map (renG vis pl)) := by
  unfold renG
  rw [sexpTree_slist, Const.para_node, List.map_map]
  rfl

theorem renG_atom (vis pl : Tree) (s : Ident) :
    renG vis pl (atom s) = GebBoot.«Modules.renStep» vis pl (sexpTree (atom s))
      ((s.map fun c ↦ leaf c.toNat).map
        (Const.para fun u rs ↦ GebBoot.«Modules.renStep» vis pl u rs)) := by
  unfold renG
  rw [sexpTree_atom, Const.para_node]

/-- The renaming written in Geb agrees with Lean's on every S-expression in the domain
{lit}`Plain`, where the visible names and the names declared with type parameters are held by
the tries, and no name {lit}`else` is declared with type parameters. -/
theorem agree_renG {vis pl : Tree} {V : Visible} {P : Polys} (hV : VisRel vis V)
    (hP : PolyRel pl P) (hElse : P.lookup "else".toList = none) :
    ∀ c : SExp, Plain c → Agree V P (renG vis pl c) c :=
  RoseTree.ind fun a cs ih hc ↦ by
    rcases a with _ | s
    · have hcs : ∀ c ∈ cs, Plain c := ((plain_node _ _).mp hc).2
      have hG : ∀ c ∈ cs, Agree V P (renG vis pl c) c := fun c h ↦ ih c h (hcs c h)
      have hrs : ∀ p ∈ cs.map (fun c ↦ (c, rename V P c)), (∀ b, ElseFree (p.2 .term b)) ∧
          ∀ b, ∀ x ∈ (p.2 .condClause b).children, ElseFree x := fun p hp ↦ by
        obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hp
        exact (hG c hc').2
      refine ⟨fun r b hr ↦ ?_, fun b ↦ ?_, fun b ↦ ?_⟩
      · change renG vis pl (slist cs) _ _ = outTree (rename V P (slist cs) r b)
        rw [renG_slist, slist, rename_node, ← slist]
        cases r with
        | term => exact renStep_term hV hP cs hcs _ hG b
        | type => exact renStep_type hV hP cs hcs _ hG _ b
        | clause => exact renStep_clause hV hP cs hcs _ hG b
        | binders => exact renStep_binders cs hcs _ hG _ b
        | datum => exact renStep_datum vis pl V P cs hcs _ _ b
        | letBinding => exact renStep_letBinding cs hcs _ hG b
        | letBindings => exact renStep_letBindings cs hcs _ hG b
        | condClause => exact renStep_condClause cs hcs _ hG b
        | pattern => exact renStep_pattern hV hP cs hcs _ hG _ b
      · rw [rename_node]
        exact elseFree_termStep hElse _ hrs b
      · rw [rename_node]
        refine elseFree_condClause _ (fun p hp ↦ ⟨?_, (hrs p hp).1⟩) b
        obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hp
        exact elseFree_plain c (hcs c hc')
    · obtain rfl : cs = [] := (((plain_node _ _).mp hc).1 s rfl).1
      refine ⟨fun r b hr ↦ ?_, fun b ↦ ?_, fun b ↦ ?_⟩
      · change renG vis pl (atom s) _ _ = outTree (rename V P (atom s) r b)
        rw [renG_atom, atom, rename_node, List.map_nil, ← atom]
        exact renStep_atom hV hP s _ r (fun h ↦ nomatch (hr h)) b
      · rw [rename_node, List.map_nil]
        exact elseFree_atomTerm hElse s b
      · rw [rename_node, List.map_nil]
        dsimp only [renameStep]
        rw [slist, RoseTree.children_node]
        exact nofun

end GebTests.Prototypes.Kernel.ModulesMirror

end
