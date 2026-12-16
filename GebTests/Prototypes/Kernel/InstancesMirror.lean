/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebTests.Prototypes.Kernel.ModulesMirror
public import GebTests.Prototypes.FreeTopos.Agreement.Printer

set_option doc.verso true

/-!
# The names of instances written in Geb

The naming of the instances of names declared with type parameters in the elaboration of modules
written in Geb, {lit}`bootstrap/modules.geb`, in the Lean the bootstrap compiler emits
({lit}`GebBoot`), agrees with its Lean counterpart, {lit}`Geb/Prototypes/Kernel/Modules.lean`:
the spelling of an S-expression is {name}`Geb.Kernel.spellOf`'s, the name of an instance
{name}`Geb.Kernel.instName`'s, a type's abbreviations expand as {name}`Geb.Kernel.expandAbbrs`
expands them, and a renamed form's uses are named and listed as {name}`Geb.Kernel.nameUses` names
and lists them.

## Main definitions

* {lit}`Bare` — the S-expressions whose atoms have no children, as the reader writes them.
* {lit}`AbbrRel` — a trie holds the type abbreviations.
* {lit}`UseShape` — the renamed S-expressions whose uses have the declaration's name first.
* {lit}`useTree`, {lit}`usesTree` — the trees of a use, and of a form with its uses named.

## Main statements

* {lit}`isTokenName_eq` — the test of a name for a token is
  {name}`Geb.Kernel.Document.isToken`.
* {lit}`spellOf_eq` — the spelling of an S-expression is {name}`Geb.Kernel.spellOf`'s.
* {lit}`instName_eq` — the name of an instance is {name}`Geb.Kernel.instName`'s.
* {lit}`expandAbbrs_eq` — the expansion of abbreviations is {name}`Geb.Kernel.expandAbbrs`.
* {lit}`nameUses_eq` — the naming of uses is {name}`Geb.Kernel.nameUses`.

## Implementation notes

The spelling written in Geb puts a space before an element's spelling only where the spellings
after it are not empty, where Lean's puts one between any two; they agree because no spelling is
empty ({lit}`spellOf_ne_nil`). A use written in Geb is the node of label 3 over the declaration's
name and the arguments, where Lean's is the declaration's name, as an atom, over the arguments
({lit}`useTree`).

## Tags

modules, instances, spelling, abbreviations, agreement, mirror
-/

@[expose] public section

namespace GebTests.Prototypes.Kernel.InstancesMirror

open Geb Geb.Kernel Document GebTests.Prototypes.Kernel.ModulesMirror
  GebTests.Prototypes.Kernel.SerializeMirror
open Geb.Kernel.ModulesTests (sexpTree)
open Geb.FreeTopos.Internal.Encode (encOpt)

/-! ## Characters -/

theorem inRange_leaf (n a b : ℕ) : GebBoot.«Reader.inRange» (leaf n) (leaf a) (leaf b) =
    ofBool (decide (a ≤ n) && decide (n ≤ b)) := by
  unfold GebBoot.«Reader.inRange»
  rw [lt_ofBool, ite_ofBool]
  by_cases h : n < a
  · rw [decide_eq_true h, show decide (a ≤ n) = false from decide_eq_false (by omega)]
    rfl
  · rw [decide_eq_false h, show decide (a ≤ n) = true from decide_eq_true (by omega),
      Bool.true_and]
    change ofBool (decide (n < b + 1)) = _
    congr 1

theorem char_beq (c d : Char) : (c == d) = (c.toNat == d.toNat) := by
  cases h : c == d
  · have : c ≠ d := fun e ↦ by rw [e, beq_self_eq_true] at h; cases h
    exact (beq_false_of_ne fun e ↦ this (Char.toNat_inj.mp e)).symm
  · rw [beq_iff_eq] at h
    rw [h, beq_self_eq_true]

theorem ite_or (b y : Bool) : (if b = true then leaf 1 else ofBool y) = ofBool (b || y) := by
  cases b <;> rfl

theorem ite_eq {α : Type} (n m : ℕ) (x y : α) :
    (if (Const.eq (leaf n) (leaf m)).label ≠ 0 then x else y) = if (n == m) = true then x else y :=
  ite_ofBool _ x y

theorem isTokenStart_eq (c : Char) :
    GebBoot.«Reader.isTokenStart» (leaf c.toNat) = ofBool (isTokenStart c) := by
  unfold GebBoot.«Reader.isTokenStart»
  simp only [inRange_leaf, ite_eq, ite_ofBool, isTokenStart, char_beq]
  rw [eq_ofBool]
  simp only [ite_or, Bool.or_assoc]
  rfl

theorem isTokenChar_eq (c : Char) :
    GebBoot.«Reader.isTokenChar» (leaf c.toNat) = ofBool (isTokenChar c) := by
  unfold GebBoot.«Reader.isTokenChar» GebBoot.«Reader.isDigit» isTokenChar isDigit
  rw [isTokenStart_eq, ite_ofBool, inRange_leaf]
  cases isTokenStart c <;> rfl

theorem foldr_isTokenChar : ∀ r : Ident,
    Const.foldr (fun x a ↦ GebBoot.«Prelude.and» (GebBoot.«Reader.isTokenChar» x) a) (leaf 1)
      (r.map fun c ↦ leaf c.toNat) = ofBool (r.all isTokenChar) :=
  List.rec rfl fun c r ih ↦ by
    rw [List.map_cons, Const.foldr, List.foldr_cons, ← Const.foldr, ih, isTokenChar_eq,
      and_ofBool, List.all_cons]

/-- The test of a name for a token is {name}`isToken`. -/
theorem isTokenName_eq (s : Ident) :
    GebBoot.«Modules.isTokenName» (s.map fun c ↦ leaf c.toNat) = ofBool (isToken s) := by
  cases s with
  | nil => rfl
  | cons c r =>
    change GebBoot.«Prelude.and» (GebBoot.«Reader.isTokenStart» (leaf c.toNat)) _ = _
    rw [foldr_isTokenChar, isTokenStart_eq, and_ofBool]
    rfl

/-! ## Spelling -/

theorem decimalChars_eq (n : ℕ) :
    GebBoot.«Typing.decimalChars» (leaf n) = (Csexp.decOf n).map fun c ↦ leaf c.toNat :=
  FreeTopos.Agreement.Printer.decimalChars_eq n

theorem intercalate_cons (sep y : Ident) (ys : List Ident) :
    ∃ t, sep.intercalate (y :: ys) = y ++ t := by
  cases ys with
  | nil => exact ⟨[], by rw [List.intercalate_singleton, List.append_nil]⟩
  | cons z zs => exact ⟨_, by rw [List.intercalate_cons_cons, List.append_assoc]⟩

/-- The spellings of a list's elements, a space apart, where none is empty. -/
theorem foldr_join : ∀ L : List Ident, (∀ x ∈ L, x ≠ []) →
    Const.foldr (fun x acc ↦ GebBoot.«Prelude.append» x
        (if (GebBoot.«Reader.nonEmpty» acc).label ≠ 0 then leaf 32 :: acc else acc)) []
      (L.map fun x ↦ x.map fun c ↦ leaf c.toNat) =
      ([' '].intercalate L).map fun c ↦ leaf c.toNat :=
  List.rec (fun _ ↦ rfl) fun x xs ih h ↦ by
    rw [List.map_cons, Const.foldr, List.foldr_cons, ← Const.foldr,
      ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy), nonEmpty_eq, ite_ofBool, append_eq]
    cases xs with
    | nil => simp
    | cons y ys =>
      obtain ⟨t, ht⟩ := intercalate_cons [' '] y ys
      have hy : y ≠ [] := h y (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [List.intercalate_cons_cons, ht]
      obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil hy
      simp

theorem spellOf_node (a : Option Ident) (cs : List SExp) :
    spellOf (RoseTree.node a cs) = match a with
      | some s => if isToken s then s else Csexp.decOf s.length ++ ':' :: s
      | none => '(' :: [' '].intercalate (cs.map spellOf) ++ [')'] := by
  unfold spellOf
  rw [RoseTree.elim_node]
  cases a <;> rfl

theorem spellOf_ne_nil (e : SExp) : spellOf e ≠ [] := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, e = RoseTree.node a cs :=
    ⟨e.label, e.children, (RoseTree.node_label_children e).symm⟩
  rw [spellOf_node]
  cases a with
  | none => exact List.cons_ne_nil _ _
  | some s =>
    dsimp only
    split
    · rename_i h
      intro hs
      rw [hs] at h
      cases h
    · exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)

/-- One step of the spelling written in Geb. -/
def spellStep (u : Tree) (rs : List (List Tree)) : List Tree :=
  if (GebBoot.«Reader.isAtom» u).label ≠ 0 then
    let cs := Const.children u
    if (GebBoot.«Modules.isTokenName» cs).label ≠ 0 then cs
    else GebBoot.«Prelude.append»
      (GebBoot.«Typing.decimalChars» (GebBoot.«Prelude.length» cs)) (leaf 58 :: cs)
  else if (GebBoot.«Reader.isList» u).label ≠ 0 then
    leaf 40 :: GebBoot.«Prelude.append»
      (Const.foldr (fun x acc ↦ GebBoot.«Prelude.append» x
        (if (GebBoot.«Reader.nonEmpty» acc).label ≠ 0 then leaf 32 :: acc else acc)) [] rs)
      (GebBoot.«Prelude.single» (leaf 41))
  else []

theorem spellOf_para : GebBoot.«Modules.spellOf» = Const.para spellStep := rfl

theorem spellOf_mk (l : ℕ) (ts : List Tree) : GebBoot.«Modules.spellOf» (RoseTree.node l ts) =
    spellStep (RoseTree.node l ts) (ts.map GebBoot.«Modules.spellOf») := by
  rw [spellOf_para, Const.para_node]

/-- The spelling of an S-expression is {name}`Geb.Kernel.spellOf`'s. -/
theorem spellOf_eq : ∀ e : SExp,
    GebBoot.«Modules.spellOf» (sexpTree e) = (spellOf e).map fun c ↦ leaf c.toNat :=
  RoseTree.ind fun a cs ih ↦ by
    rw [sexpTree_node, spellOf_node]
    cases a with
    | some s =>
      dsimp only
      rw [spellOf_mk]
      unfold spellStep
      rw [show GebBoot.«Reader.isAtom» (RoseTree.node 1
        (s.map fun c ↦ leaf c.toNat)) = ofBool true from rfl, ite_ofBool]
      simp only [↓reduceIte]
      rw [Const.children, RoseTree.children_node, isTokenName_eq, ite_ofBool]
      cases isToken s
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [length_eq, List.length_map, decimalChars_eq, append_eq, List.map_append,
          List.map_cons]
        rfl
      · simp only [↓reduceIte]
    | none =>
      dsimp only
      have hmap : (cs.map sexpTree).map GebBoot.«Modules.spellOf» =
          (cs.map spellOf).map fun x ↦ x.map fun c ↦ leaf c.toNat := by
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun c hc ↦ ih c hc
      rw [spellOf_mk, hmap]
      unfold spellStep
      rw [show GebBoot.«Reader.isAtom» (RoseTree.node 2
        (cs.map sexpTree)) = ofBool false from rfl, show GebBoot.«Reader.isList» (RoseTree.node 2
        (cs.map sexpTree)) = ofBool true from rfl, ite_ofBool, ite_ofBool]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [foldr_join _ fun x hx ↦ by
          obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
          exact spellOf_ne_nil c,
        append_eq, single_eq]
      simp

/-! ## Instances -/

/-- The name of an instance is {name}`Geb.Kernel.instName`'s. -/
theorem instName_eq (s : Ident) (args : List SExp) :
    GebBoot.«Modules.instName» (nameTree s) (args.map sexpTree) = nameTree (instName s args) := by
  unfold GebBoot.«Modules.instName»
  rw [atomOf_eq, outTree_atom, show GebBoot.«Modules.mkList» (sexpTree (atom s) ::
    args.map sexpTree) = sexpTree (slist (atom s :: args)) by rw [sexpTree_slist]; rfl,
    spellOf_eq]
  rfl

/-! ## Abbreviations -/

/-- An S-expression whose atoms have no children, as the reader writes it. -/
def Bare : SExp → Prop :=
  RoseTree.elim fun a rs ↦ (a.isSome → rs = []) ∧ ∀ r ∈ rs, r

theorem bare_node (a : Option Ident) (cs : List SExp) :
    Bare (RoseTree.node a cs) ↔ (a.isSome → cs = []) ∧ ∀ c ∈ cs, Bare c := by
  unfold Bare
  rw [RoseTree.elim_node, List.forall_mem_map, List.map_eq_nil_iff]

/-- A trie holds the type abbreviations: each name has the tree of the type it abbreviates. -/
def AbbrRel (abbrs : Tree) (A : Abbrs) : Prop :=
  ∀ s, GebBoot.«Trie.find» (nameTree s) abbrs = encOpt ((A.lookup s).map sexpTree)

/-- One step of the expansion of abbreviations written in Geb. -/
def expandStep (abbrs u : Tree) (rs : List Tree) : Tree :=
  if (GebBoot.«Reader.isAtom» u).label ≠ 0 then
    let r := GebBoot.«Trie.find» (GebBoot.«Reader.nameOf» u) abbrs
    if (GebBoot.«Prelude.isSome» r).label ≠ 0 then GebBoot.«Prelude.get» r else u
  else if (GebBoot.«Reader.isList» u).label ≠ 0 then GebBoot.«Modules.mkList» rs
  else u

theorem expandAbbrs_mk (abbrs : Tree) (l : ℕ) (ts : List Tree) :
    GebBoot.«Modules.expandAbbrs» abbrs (RoseTree.node l ts) =
      expandStep abbrs (RoseTree.node l ts) (ts.map (GebBoot.«Modules.expandAbbrs» abbrs)) := by
  rw [show GebBoot.«Modules.expandAbbrs» abbrs = Const.para (expandStep abbrs) from rfl,
    Const.para_node]

theorem expandAbbrs_atom (A : Abbrs) (s : Ident) :
    expandAbbrs A (atom s) = (A.lookup s).getD (atom s) := by
  unfold expandAbbrs atom
  rw [RoseTree.elim_node]
  rfl

theorem expandAbbrs_slist (A : Abbrs) (cs : List SExp) :
    expandAbbrs A (slist cs) = slist (cs.map (expandAbbrs A)) := by
  unfold slist
  rw [expandAbbrs, RoseTree.elim_node]

/-- The expansion of abbreviations written in Geb is {name}`Geb.Kernel.expandAbbrs`. -/
theorem expandAbbrs_eq {abbrs : Tree} {A : Abbrs} (hA : AbbrRel abbrs A) : ∀ e : SExp, Bare e →
    GebBoot.«Modules.expandAbbrs» abbrs (sexpTree e) = sexpTree (expandAbbrs A e) :=
  RoseTree.ind fun a cs ih hb ↦ by
    rw [bare_node] at hb
    cases a with
    | some s =>
      obtain rfl := hb.1 rfl
      rw [show RoseTree.node (some s) [] = atom s from rfl, expandAbbrs_atom, sexpTree_atom,
        expandAbbrs_mk]
      unfold expandStep
      rw [show GebBoot.«Reader.isAtom» (RoseTree.node 1
        (s.map fun c ↦ leaf c.toNat)) = ofBool true from rfl, ite_ofBool]
      simp only [↓reduceIte]
      rw [show RoseTree.node 1 (s.map fun c ↦ leaf c.toNat) = sexpTree (atom s) from
        (sexpTree_atom s).symm, nameOf_atom, hA, isSome_encOpt]
      cases A.lookup s with
      | some t => exact get_encOpt _
      | none => rfl
    | none =>
      rw [← slist, expandAbbrs_slist, sexpTree_slist]
      have hmap : (cs.map sexpTree).map (GebBoot.«Modules.expandAbbrs» abbrs) =
          (cs.map (expandAbbrs A)).map sexpTree := by
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun c hc ↦ ih c hc (hb.2 c hc)
      rw [expandAbbrs_mk, hmap]
      unfold expandStep
      rw [show GebBoot.«Reader.isAtom» (RoseTree.node 2
        (cs.map sexpTree)) = ofBool false from rfl, show GebBoot.«Reader.isList» (RoseTree.node 2
        (cs.map sexpTree)) = ofBool true from rfl, ite_ofBool, ite_ofBool]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sexpTree_slist]
      rfl

/-! ## Uses -/

/-- An S-expression whose atoms with children, the uses of names declared with type parameters,
have for first child an atom without children, the name of the declaration, as the renaming
writes them ({name}`polyUse`). -/
def UseShape : SExp → Prop :=
  RoseTree.para fun a ps ↦
    (a.isSome → ∀ d ∈ (ps.map Prod.fst).head?, d.children = [] ∧ d.label.isSome) ∧ ∀ p ∈ ps, p.2

theorem useShape_node (a : Option Ident) (cs : List SExp) :
    UseShape (RoseTree.node a cs) ↔
      (a.isSome → ∀ d ∈ cs.head?, d.children = [] ∧ d.label.isSome) ∧ ∀ c ∈ cs, UseShape c := by
  unfold UseShape
  simp only [RoseTree.para_node, List.map_map, Function.comp_def, List.map_id',
    List.forall_mem_map]

/-- The tree of a use written in Geb: the node of label 3 over the declaration's name and the
trees of the arguments. -/
def useTree (u : SExp) : Tree := mk 3 (nameTree (u.label.getD []) :: u.children.map sexpTree)

theorem useTree_node (a : Option Ident) (cs : List SExp) :
    useTree (RoseTree.node a cs) = mk 3 (nameTree (a.getD []) :: cs.map sexpTree) := by
  unfold useTree
  rw [RoseTree.label_node, RoseTree.children_node]

/-- The tree of a form with its uses named, and the uses, written in Geb: the node over the form's
tree and the node of the uses' trees. -/
def usesTree (p : SExp × List SExp) : Tree :=
  GebBoot.«Reader.node2» (leaf 0) (sexpTree p.1) (mk 0 (p.2.map useTree))

/-- One step of the naming of uses written in Geb. -/
def usesStep (abbrs u : Tree) (rs : List Tree) : Tree :=
  let cs := Const.foldr (fun r acc ↦ Const.child r (leaf 0) :: acc) [] rs
  let uses := GebBoot.«Modules.concat»
    (Const.foldr (fun r acc ↦ Const.children (Const.child r (leaf 1)) :: acc) [] rs)
  if (GebBoot.«Prelude.and» (Const.eq (Const.label u) (leaf 3))
      (Const.lt (leaf 1) (Const.arity u))).label ≠ 0 then
    let args := Const.foldr (fun a acc ↦ GebBoot.«Modules.expandAbbrs» abbrs a :: acc) []
      (GebBoot.«Prelude.drop» (leaf 2) cs)
    GebBoot.«Reader.node2» (leaf 0)
      (GebBoot.«Modules.atomOf»
        (GebBoot.«Modules.instName» (GebBoot.«Prelude.at» cs (leaf 0)) args))
      (Const.node (leaf 0) (GebBoot.«Prelude.append» uses (GebBoot.«Prelude.single»
        (Const.node (leaf 3) (GebBoot.«Prelude.at» cs (leaf 1) :: args)))))
  else
    GebBoot.«Reader.node2» (leaf 0) (Const.node (Const.label u) cs) (Const.node (leaf 0) uses)

theorem nameUses_mk (abbrs : Tree) (l : ℕ) (ts : List Tree) :
    GebBoot.«Modules.nameUses» abbrs (RoseTree.node l ts) =
      usesStep abbrs (RoseTree.node l ts) (ts.map (GebBoot.«Modules.nameUses» abbrs)) := by
  rw [show GebBoot.«Modules.nameUses» abbrs = Const.para (usesStep abbrs) from rfl,
    Const.para_node]

theorem node2_eq (l x y : Tree) : GebBoot.«Reader.node2» l x y = RoseTree.node l.label [x, y] :=
  rfl

theorem foldr_fst (ps : List (SExp × List SExp)) :
    Const.foldr (fun r acc ↦ Const.child r (leaf 0) :: acc) [] (ps.map usesTree) =
      ps.map fun p ↦ sexpTree p.1 := by
  rw [Const.foldr, List.foldr_map]
  exact List.rec rfl (fun p ps ih ↦ by rw [List.foldr_cons, ih, List.map_cons]; rfl) ps

theorem concat_eq : ∀ L : List (List Tree), GebBoot.«Modules.concat» L = L.flatten :=
  List.rec rfl fun x L ih ↦ by
    change GebBoot.«Prelude.append» x (GebBoot.«Modules.concat» L) = _
    rw [ih, append_eq, List.flatten_cons]

theorem concat_snd (ps : List (SExp × List SExp)) :
    GebBoot.«Modules.concat» (Const.foldr (fun r acc ↦
      Const.children (Const.child r (leaf 1)) :: acc) [] (ps.map usesTree)) =
      (ps.flatMap Prod.snd).map useTree := by
  rw [concat_eq, Const.foldr, List.foldr_map]
  refine List.rec rfl (fun p ps ih ↦ ?_) ps
  rw [List.foldr_cons, List.flatten_cons, ih, List.flatMap_cons, List.map_append,
    TrieMirror.child_eq, usesTree, node2_eq, RoseTree.children_node]
  change Const.children (mk 0 (p.2.map useTree)) ++ _ = _
  rw [Const.children, RoseTree.children_node]

/-- The naming of uses written in Geb at a node that is not a use. -/
theorem usesStep_else (abbrs : Tree) (l : ℕ) (ts rs : List Tree)
    (h : (l == 3 && decide (1 < ts.length)) = false) :
    usesStep abbrs (RoseTree.node l ts) rs = GebBoot.«Reader.node2» (leaf 0)
      (RoseTree.node l (Const.foldr (fun r acc ↦ Const.child r (leaf 0) :: acc) [] rs))
      (mk 0 (GebBoot.«Modules.concat»
        (Const.foldr (fun r acc ↦ Const.children (Const.child r (leaf 1)) :: acc) [] rs))) := by
  unfold usesStep
  rw [show Const.label (RoseTree.node l ts) = leaf l from rfl, FreeTopos.Agreement.Base.arity_eq,
    RoseTree.children_node, eq_ofBool, lt_ofBool, and_ofBool, h, ite_ofBool]
  rfl

/-- The naming of uses written in Geb leaves the tree of a name. -/
theorem nameUses_chars (abbrs : Tree) {l : ℕ} (hl : l ≠ 3) (s : Ident) :
    GebBoot.«Modules.nameUses» abbrs (RoseTree.node l (s.map fun c ↦ leaf c.toNat)) =
      GebBoot.«Reader.node2» (leaf 0) (RoseTree.node l (s.map fun c ↦ leaf c.toNat)) (mk 0 []) := by
  have hleaf (n : ℕ) : GebBoot.«Modules.nameUses» abbrs (leaf n) =
      GebBoot.«Reader.node2» (leaf 0) (leaf n) (mk 0 []) := by
    rw [show leaf n = RoseTree.node n [] from rfl, nameUses_mk,
      usesStep_else _ _ _ _ (by rw [show decide (1 < [].length) = false from rfl, Bool.and_false])]
    rfl
  rw [nameUses_mk, usesStep_else _ _ _ _ (by rw [beq_false_of_ne hl, Bool.false_and]),
    List.map_congr_left (g := fun c ↦ GebBoot.«Reader.node2» (leaf 0) c (mk 0 [])) fun c hc ↦ by
      obtain ⟨d, -, rfl⟩ := List.mem_map.mp hc
      exact hleaf d.toNat]
  generalize s.map (fun c ↦ leaf c.toNat) = ts
  have h1 : ∀ ts : List Tree, Const.foldr (fun r acc ↦ Const.child r (leaf 0) :: acc) []
      (ts.map fun c ↦ GebBoot.«Reader.node2» (leaf 0) c (mk 0 [])) = ts :=
    List.rec rfl fun t ts ih ↦ by
      rw [List.map_cons, Const.foldr, List.foldr_cons, ← Const.foldr, ih]
      rfl
  have h2 : ∀ ts : List Tree, GebBoot.«Modules.concat» (Const.foldr (fun r acc ↦
      Const.children (Const.child r (leaf 1)) :: acc) []
      (ts.map fun c ↦ GebBoot.«Reader.node2» (leaf 0) c (mk 0 []))) = [] :=
    List.rec rfl fun t ts ih ↦ by
      rw [List.map_cons, Const.foldr, List.foldr_cons, ← Const.foldr, concat_eq,
        List.flatten_cons, ← concat_eq, ih, TrieMirror.child_eq, node2_eq, RoseTree.children_node]
      rfl
  rw [h1, h2]

theorem nameUses_node (A : Abbrs) (a : Option Ident) (cs : List SExp) :
    nameUses A (RoseTree.node a cs) = nameUsesStep A a (cs.map (nameUses A)) := by
  unfold nameUses
  rw [RoseTree.elim_node]

theorem nameUsesStep_none (A : Abbrs) (rs : List (SExp × List SExp)) :
    nameUsesStep A none rs = (RoseTree.node none (rs.map Prod.fst), rs.flatMap Prod.snd) := by
  unfold nameUsesStep
  cases rs.map Prod.fst <;> rfl

theorem nameUses_nameTree (abbrs : Tree) (s : Ident) :
    GebBoot.«Modules.nameUses» abbrs (nameTree s) =
      GebBoot.«Reader.node2» (leaf 0) (nameTree s) (mk 0 []) :=
  nameUses_chars abbrs (by decide) s

theorem nameUses_atom (A : Abbrs) (s : Ident) : nameUses A (atom s) = (atom s, []) := by
  unfold atom
  rw [nameUses_node]
  rfl

theorem nameUsesStep_some_nil (A : Abbrs) (s : Ident) :
    nameUsesStep A (some s) [] = (atom s, []) := rfl

theorem nameUsesStep_some_cons (A : Abbrs) (s : Ident) (r : SExp × List SExp)
    (rs : List (SExp × List SExp)) : nameUsesStep A (some s) (r :: rs) =
      (atom (instName s ((rs.map Prod.fst).map (expandAbbrs A))),
        (r :: rs).flatMap Prod.snd ++ [RoseTree.node r.1.label
          ((rs.map Prod.fst).map (expandAbbrs A))]) := rfl

/-- The forms {name}`Geb.Kernel.nameUses` names have no uses left. -/
theorem bare_nameUses (A : Abbrs) : ∀ e : SExp, Bare (nameUses A e).1 :=
  RoseTree.ind fun a cs ih ↦ by
    rw [nameUses_node]
    cases a with
    | none =>
      rw [nameUsesStep_none, bare_node, List.map_map]
      refine ⟨fun h ↦ (nomatch h), fun c hc ↦ ?_⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      exact ih d hd
    | some s =>
      cases cs with
      | nil => exact (bare_node _ _).mpr ⟨fun _ ↦ rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
      | cons d args =>
        rw [List.map_cons, nameUsesStep_some_cons]
        exact (bare_node _ _).mpr ⟨fun _ ↦ rfl, fun _ h ↦ absurd h List.not_mem_nil⟩

theorem child_node2_zero (x y : Tree) :
    Const.child (GebBoot.«Reader.node2» (leaf 0) x y) (leaf 0) = x := by
  rw [TrieMirror.child_eq, node2_eq, RoseTree.children_node]
  rfl

theorem child_node2_one (x y : Tree) :
    Const.child (GebBoot.«Reader.node2» (leaf 0) x y) (leaf 1) = y := by
  rw [TrieMirror.child_eq, node2_eq, RoseTree.children_node]
  rfl

theorem children_mk (l : ℕ) (ts : List Tree) : Const.children (mk l ts) = ts := by
  rw [Const.children, RoseTree.children_node]

theorem foldr_expand {abbrs : Tree} {A : Abbrs} (hA : AbbrRel abbrs A)
    (ps : List (SExp × List SExp)) (hps : ∀ p ∈ ps, Bare p.1) :
    Const.foldr (fun a acc ↦ GebBoot.«Modules.expandAbbrs» abbrs a :: acc) []
      (ps.map fun p ↦ sexpTree p.1) = ((ps.map Prod.fst).map (expandAbbrs A)).map sexpTree := by
  rw [Const.foldr, List.foldr_map, List.map_map, List.map_map]
  refine List.rec (fun _ ↦ rfl) (fun p ps ih hps ↦ ?_) ps hps
  rw [List.foldr_cons, ih fun q hq ↦ hps q (List.mem_cons_of_mem _ hq),
    expandAbbrs_eq hA _ (hps p List.mem_cons_self), List.map_cons]
  rfl

theorem foldr_cons₂ {α β : Type} (f : α → β → β) (z : β) (x y : α) (L : List α) :
    Const.foldr f z (x :: y :: L) = f x (f y (Const.foldr f z L)) := rfl

theorem outTree_use (s p : Ident) (args : List SExp) :
    outTree (RoseTree.node (some s) (atom p :: args)) =
      mk 3 (nameTree s :: nameTree p :: args.map outTree) := by
  unfold outTree
  rw [RoseTree.elim_node, List.map_cons]
  change mk 3 (nameTree s :: mk 0 (outTree (atom p)).children :: _) = _
  rw [outTree_atom, children_atom']
  rfl

/-- The naming of uses written in Geb is {name}`Geb.Kernel.nameUses`. -/
theorem nameUses_eq {abbrs : Tree} {A : Abbrs} (hA : AbbrRel abbrs A) : ∀ e : SExp, UseShape e →
    GebBoot.«Modules.nameUses» abbrs (outTree e) = usesTree (nameUses A e) :=
  RoseTree.ind fun a cs ih hu ↦ by
    rw [useShape_node] at hu
    rw [nameUses_node]
    cases a with
    | none =>
      have hmap : (cs.map outTree).map (GebBoot.«Modules.nameUses» abbrs) =
          (cs.map (nameUses A)).map usesTree := by
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun c hc ↦ ih c hc (hu.2 c hc)
      rw [← slist, outTree_slist, nameUses_mk, hmap, usesStep_else _ _ _ _ rfl, foldr_fst,
        concat_snd, usesTree]
      change _ = GebBoot.«Reader.node2» (leaf 0)
        (sexpTree (RoseTree.node none ((cs.map (nameUses A)).map Prod.fst))) _
      rw [nameUsesStep_none, sexpTree_node, List.map_map, List.map_map, List.map_map]
      rfl
    | some s =>
      cases cs with
      | nil =>
        rw [show RoseTree.node (some s) [] = atom s from rfl, outTree_atom, sexpTree_atom,
          nameUses_chars abbrs (by decide) s, List.map_nil, nameUsesStep_some_nil, usesTree,
          sexpTree_atom]
        rfl
      | cons d args =>
        obtain ⟨hd, hl⟩ := hu.1 rfl d rfl
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hl
        obtain rfl : d = atom p := by rw [← RoseTree.node_label_children d, hd, hp]; rfl
        have hmap : (args.map outTree).map (GebBoot.«Modules.nameUses» abbrs) =
            (args.map (nameUses A)).map usesTree := by
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun c hc ↦
            ih c (List.mem_cons_of_mem _ hc) (hu.2 c (List.mem_cons_of_mem _ hc))
        rw [outTree_use, nameUses_mk, List.map_cons, List.map_cons, hmap, nameUses_nameTree,
          nameUses_nameTree, List.map_cons, nameUses_atom, nameUsesStep_some_cons]
        unfold usesStep
        simp only [foldr_cons₂, foldr_fst, child_node2_zero, child_node2_one, children_mk,
          FreeTopos.Agreement.Base.arity_eq, RoseTree.children_node, List.length_cons]
        rw [show Const.label (RoseTree.node 3 (nameTree s :: nameTree p :: args.map outTree)) =
          leaf 3 from rfl, eq_ofBool, lt_ofBool, and_ofBool, ite_ofBool]
        simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq, List.length_map,
          show 1 < args.length + 1 + 1 by omega, ↓reduceIte, at_eq, List.getD_cons_zero,
          List.getD_cons_succ, drop_eq, List.drop_succ_cons, List.drop_zero]
        rw [foldr_expand hA _ fun q hq ↦ by
          obtain ⟨c, -, rfl⟩ := List.mem_map.mp hq
          exact bare_nameUses A c, instName_eq, atomOf_eq, outTree_atom, concat_eq,
          List.flatten_cons, List.flatten_cons, ← concat_eq, concat_snd, append_eq, single_eq,
          usesTree, List.flatMap_cons, List.nil_append, List.map_append]
        simp only [List.map_cons, List.map_nil, useTree_node, label_atom, Option.getD_some,
          List.nil_append]
        rfl

end GebTests.Prototypes.Kernel.InstancesMirror

end
