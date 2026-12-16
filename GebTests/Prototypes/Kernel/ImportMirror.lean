/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebTests.Prototypes.Kernel.StateMirror

set_option doc.verso true

/-!
# The reading of imports and named telescopes written in Geb

The reading of an import and the expansion of named telescopes in the elaboration of modules
written in Geb, {lit}`bootstrap/modules.geb`, in the Lean the bootstrap compiler emits
({lit}`GebBoot`), agree with their Lean counterparts in
{lit}`Geb/Prototypes/Kernel/Modules.lean`.

## Main definitions

* {lit}`specTree` — an import's module path, arguments and the name it is imported as, as Geb
  writes them.
* {lit}`shTree` — the shape of a parameter, as Geb writes it.
* {lit}`xfTree` — the forms and the shape a module's parameters expand to, as Geb writes them.
* {lit}`IfaceRel` — the interfaces of a registry written in Geb are those of a Lean registry.

## Main statements

* {lit}`importSpec_eq` — the reading of an import agrees with {name}`Geb.Kernel.importSpec`.
* {lit}`importAs_eq` — the qualification of an import's exports agrees with
  {name}`Geb.Kernel.importAs`.
* {lit}`substAtoms_eq` — the renaming of atoms agrees with {name}`Geb.Kernel.substAtoms`.
* {lit}`telescopeArgs_eq` — the reading of the arguments of named telescopes agrees with
  {name}`Geb.Kernel.telescopeArgs`.
* {lit}`expandTelescopesG_eq` — the expansion of named telescopes agrees with
  {name}`Geb.Kernel.expandTelescopes`.

## Tags

modules, imports, telescopes, agreement, mirror
-/

@[expose] public section

namespace GebTests.Prototypes.Kernel.ImportMirror

open Geb Geb.Kernel Document GebTests.Prototypes.Kernel.ModulesMirror
  GebTests.Prototypes.Kernel.TrieMirror GebTests.Prototypes.Kernel.InstancesMirror
  GebTests.Prototypes.Kernel.StateMirror
open Geb.Kernel.ModulesTests (sexpTree)
open Geb.FreeTopos.Internal.Encode (encOpt)

/-! ## The import specification -/

/-- The module path and arguments an import names, as {name}`Geb.Kernel.importSpec` reads
them. -/
def importHead (m : SExp) : Option (Ident × List SExp) :=
  match m.label, m.children with
  | some p, _ => some (p, [])
  | none, h :: args => h.label.map fun p ↦ (p, args)
  | none, [] => none

/-- A module path and its arguments as Geb writes them. -/
def headTree (x : Ident × List SExp) : Tree :=
  GebBoot.«Reader.node2» (leaf 0) (nameTree x.1) (Const.node (leaf 0) (x.2.map sexpTree))

/-- An import's module path, arguments and the name it is imported as, as Geb writes them. -/
def specTree (x : Ident × List SExp × Option Ident) : Tree :=
  Const.node (leaf 0) [nameTree x.1, Const.node (leaf 0) (x.2.1.map sexpTree),
    encOpt (x.2.2.map nameTree)]

/-- The module path and arguments an import names, read in Geb. -/
def gebHead (m : Tree) : Tree :=
  if (GebBoot.«Reader.isAtom» m).label ≠ 0 then
    GebBoot.«Prelude.some»
      (GebBoot.«Reader.node2» (leaf 0) (GebBoot.«Reader.nameOf» m) (Const.node (leaf 0) []))
  else if (if (GebBoot.«Reader.isList» m).label ≠ 0 then
      if (GebBoot.«Reader.nonEmpty» (Const.children m)).label ≠ 0 then
        GebBoot.«Reader.isAtom» (Const.child m (leaf 0)) else leaf 0 else leaf 0).label ≠ 0 then
    GebBoot.«Prelude.some» (GebBoot.«Reader.node2» (leaf 0)
      (GebBoot.«Reader.nameOf» (Const.child m (leaf 0)))
      (Const.node (leaf 0) (GebBoot.«Prelude.drop» (leaf 1) (Const.children m))))
  else GebBoot.«Prelude.none»

/-- The reading of an import written in Geb. -/
def gebImportSpec (e : Tree) : Tree :=
  let es := Const.children e
  let k := Const.arity e
  let h := gebHead (GebBoot.«Prelude.at» es (leaf 1))
  if (GebBoot.«Prelude.isSome» h).label ≠ 0 then
    if (Const.eq k (leaf 2)).label ≠ 0 then
      GebBoot.«Prelude.some» (Const.node (leaf 0)
        [Const.child (GebBoot.«Prelude.get» h) (leaf 0),
          Const.child (GebBoot.«Prelude.get» h) (leaf 1), GebBoot.«Prelude.none»])
    else if (if (Const.eq k (leaf 4)).label ≠ 0 then
        if (GebBoot.«Reader.named» (GebBoot.«Prelude.at» es (leaf 2))
            GebBoot.«Modules.kwAs»).label ≠ 0 then
          GebBoot.«Reader.isAtom» (GebBoot.«Prelude.at» es (leaf 3))
        else leaf 0
      else leaf 0).label ≠ 0 then
      GebBoot.«Prelude.some» (Const.node (leaf 0)
        [Const.child (GebBoot.«Prelude.get» h) (leaf 0),
          Const.child (GebBoot.«Prelude.get» h) (leaf 1),
          GebBoot.«Prelude.some» (GebBoot.«Reader.nameOf» (GebBoot.«Prelude.at» es (leaf 3)))])
    else GebBoot.«Prelude.none»
  else GebBoot.«Prelude.none»

theorem importSpec_geb (e : Tree) : GebBoot.«Modules.importSpec» e = gebImportSpec e := rfl

theorem kwAs_eq : GebBoot.«Modules.kwAs» = nameTree "as".toList := rfl

theorem some_eq (t : Tree) : GebBoot.«Prelude.some» t = encOpt (some t) := rfl

theorem none_eq : GebBoot.«Prelude.none» = encOpt none := rfl

/-- The module path and arguments an import names, read in Geb, are Lean's. -/
theorem gebHead_sexp (m : SExp) (hm : Plain m) :
    gebHead (sexpTree m) = encOpt ((importHead m).map headTree) := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, m = RoseTree.node a cs :=
    ⟨m.label, m.children, (RoseTree.node_label_children m).symm⟩
  rw [plain_node] at hm
  unfold gebHead importHead
  rw [isAtom_sexpTree, isList_sexpTree, RoseTree.label_node, RoseTree.children_node, ite_ofBool]
  cases a with
  | some s =>
    obtain rfl := hm.1 s rfl
    rw [nameOf_node]
    rfl
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.isNone_none]
    rw [← slist, sexpTree_slist, Const.children, RoseTree.children_node]
    simp only [nonEmpty_eq, ite_ofBool]
    cases cs with
    | nil => rfl
    | cons h args =>
      simp only [List.map_cons, List.isEmpty_cons, Bool.not_false, ↓reduceIte]
      rw [TrieMirror.child_eq, RoseTree.children_node, label_leaf, List.getD_cons_zero,
        isAtom_sexpTree]
      obtain ⟨b, ds, rfl⟩ : ∃ b ds, h = RoseTree.node b ds :=
        ⟨h.label, h.children, (RoseTree.node_label_children h).symm⟩
      have hh := (plain_node _ _).mp (hm.2 _ List.mem_cons_self)
      rw [RoseTree.label_node, ite_ofBool]
      cases b with
      | none => rfl
      | some p =>
        obtain rfl := hh.1 p rfl
        rw [nameOf_node, drop_eq, List.drop_succ_cons, List.drop_zero]
        rfl

/-- The reading of an import written in Geb agrees with {name}`Geb.Kernel.importSpec`. -/
theorem importSpec_eq (cs : List SExp) (hcs : ∀ c ∈ cs, Plain c) :
    GebBoot.«Modules.importSpec» (sexpTree (slist cs)) =
      encOpt ((importSpec (slist cs)).map specTree) := by
  have h0 : gebHead (leaf 0) = encOpt none := rfl
  rw [importSpec_geb]
  unfold gebImportSpec importSpec
  rw [children_slist, arity_slist]
  simp only [slist, RoseTree.children_node]
  rcases cs with _ | ⟨a, _ | ⟨m, _ | ⟨x, _ | ⟨n, _ | ⟨y, ys⟩⟩⟩⟩⟩ <;>
    simp only [List.map_cons, List.map_nil, at_eq, List.getD_cons_zero, List.getD_cons_succ,
      List.getD_nil, List.length_cons, List.length_nil, eq_ofBool, h0, isSome_encOpt, ite_ofBool]
  · rfl
  · rfl
  · change _ = encOpt (((importHead m).map fun x ↦ (x.1, x.2, none)).map specTree)
    rw [gebHead_sexp m (hcs m (by simp))]
    cases importHead m with
    | none => rfl
    | some h =>
      simp only [Option.map_some, isSome_encOpt, get_encOpt, Option.isSome_some, ite_ofBool,
        ↓reduceIte]
      rw [headTree, child_node2_zero, child_node2_one]
      rfl
  · rw [gebHead_sexp m (hcs m (by simp))]
    cases importHead m <;> rfl
  · change _ = encOpt ((if isKw x "as" = true then (importHead m).bind fun a ↦
      (n.label).map fun nm ↦ (a.1, a.2, some nm) else none).map specTree)
    rw [gebHead_sexp m (hcs m (by simp)), kwAs_eq, named_eq, isAtom_sexpTree]
    obtain ⟨b, ds, rfl⟩ : ∃ b ds, n = RoseTree.node b ds :=
      ⟨n.label, n.children, (RoseTree.node_label_children n).symm⟩
    have hn := (plain_node b ds).mp (hcs _ (by simp))
    rw [RoseTree.label_node]
    cases importHead m with
    | none => cases isKw x "as" <;> rfl
    | some h =>
      simp only [Option.map_some, isSome_encOpt, get_encOpt]
      rw [headTree, child_node2_zero, child_node2_one]
      cases isKw x "as" with
      | false => rfl
      | true =>
        cases b with
        | none => rfl
        | some q =>
          obtain rfl := hn.1 q rfl
          rw [nameOf_node]
          rfl
  · rw [gebHead_sexp m (hcs m (by simp))]
    have e2 : (ys.length + 1 + 1 + 1 + 1 + 1 == 2) = false := beq_false_of_ne (by omega)
    have e4 : (ys.length + 1 + 1 + 1 + 1 + 1 == 4) = false := beq_false_of_ne (by omega)
    rw [e2, e4]
    cases importHead m <;> rfl

/-! ## The names an import makes visible -/

/-- A name, a character and a name joined, written in Geb. -/
theorem nameCat_eq (n s : Ident) (c : Char) :
    GebBoot.«Modules.nameCat» (nameTree n) (leaf c.toNat) (nameTree s) =
      nameTree (n ++ c :: s) := by
  unfold GebBoot.«Modules.nameCat»
  rw [nameTree, nameTree, Const.children, Const.children, RoseTree.children_node,
    RoseTree.children_node, SerializeMirror.append_eq, nameTree, List.map_append, List.map_cons]
  rfl

/-- The names an import makes visible, written in Geb, are {name}`Geb.Kernel.importAs`'s. -/
theorem importAs_eq (as? : Option Ident) (es : Visible) :
    GebBoot.«Modules.importAs» (encOpt (as?.map nameTree)) (es.map pairTree) =
      (importAs as? es).map pairTree := by
  unfold GebBoot.«Modules.importAs» importAs
  rw [Const.foldr]
  refine List.rec rfl (fun e es ih ↦ ?_) es
  rw [List.map_cons, List.foldr_cons, ih, List.map_cons, List.map_cons, pairTree,
    child_node2_zero, child_node2_one, isSome_encOpt, ite_ofBool]
  cases as? with
  | none => rfl
  | some n =>
    simp only [Option.map_some, Option.isSome_some, ↓reduceIte, get_encOpt]
    rw [show (46 : ℕ) = '.'.toNat from rfl, nameCat_eq]
    rfl

/-! ## The renaming of atoms -/

/-- The trie of a list of names with their values holds the value of each name's first entry. -/
theorem find_putAll (σ : List (Ident × Ident)) (x : Ident) :
    GebBoot.«Trie.find» (nameTree x) (GebBoot.«Trie.putAll» (σ.map pairTree) GebBoot.«Trie.empty») =
      encOpt ((σ.lookup x).map nameTree) := by
  unfold GebBoot.«Trie.putAll»
  rw [Const.foldr]
  refine List.rec (find_empty _) (fun ⟨k, v⟩ σ ih ↦ ?_) σ
  rw [List.map_cons, List.foldr_cons, pairTree, child_node2_zero, child_node2_one, find_put, ih,
    lookup_cons_ite]
  by_cases h : x = k
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (congrArg nameTree h)),
      ite_eq_left_of_eq_true _ _ (eq_true h)]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun e ↦ h (nameTree_injective e)),
      ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- The renaming of atoms written in Geb agrees with {name}`Geb.Kernel.substAtoms` on every
S-expression in the domain {lit}`Plain`. -/
theorem substAtoms_eq (σ : List (Ident × Ident)) :
    ∀ e : SExp, Plain e →
      GebBoot.«Modules.substAtoms» (GebBoot.«Trie.putAll» (σ.map pairTree) GebBoot.«Trie.empty»)
        (sexpTree e) = sexpTree (substAtoms σ e) :=
  RoseTree.ind fun a cs ih he ↦ by
    rw [plain_node] at he
    unfold GebBoot.«Modules.substAtoms» substAtoms
    rw [RoseTree.elim_node]
    cases a with
    | some s =>
      obtain rfl := he.1 s rfl
      have ha : RoseTree.node 1 (s.map fun c ↦ leaf c.toNat) = sexpTree (atom s) :=
        (sexpTree_atom s).symm
      rw [← atom, sexpTree_atom, Const.para_node, ha]
      dsimp only
      rw [isAtom_sexpTree, label_atom, nameOf_atom, find_putAll, isSome_encOpt]
      simp only [Option.isSome_some, ite_ofBool, ↓reduceIte, List.map_nil]
      cases σ.lookup s with
      | none => rfl
      | some fl =>
        simp only [Option.map_some, Option.isSome_some, ↓reduceIte, get_encOpt, Option.getD_some]
        rw [atomOf_eq, outTree_atom]
    | none =>
      have hl : RoseTree.node 2 (cs.map sexpTree) = sexpTree (slist cs) := (sexpTree_slist cs).symm
      rw [← slist, sexpTree_slist, Const.para_node, hl]
      dsimp only
      rw [isAtom_sexpTree, isList_sexpTree, label_slist]
      simp only [Option.isSome_none, ite_ofBool, Bool.false_eq_true, ↓reduceIte,
        Option.isNone_none]
      rw [List.map_map, ← slist, sexpTree_slist, List.map_map]
      exact congrArg (mk 2) (List.map_congr_left fun c hc ↦ ih c hc (he.2 c hc))

/-! ## The names parameters bind -/

/-- The name a parameter's signature binds, as {name}`Geb.Kernel.paramName?` reads it. -/
def sigName (sig : SExp) : Option Ident :=
  match sig.label with
  | some s => some s
  | none => sig.children.head?.bind (·.label)

/-- The name a parameter's signature binds, read in Geb. -/
def gebSigName (x : Tree) : Tree :=
  if (GebBoot.«Reader.isAtom» x).label ≠ 0 then GebBoot.«Prelude.some» (GebBoot.«Reader.nameOf» x)
  else if (if (GebBoot.«Reader.isList» x).label ≠ 0 then
      if (GebBoot.«Reader.nonEmpty» (Const.children x)).label ≠ 0 then
        GebBoot.«Reader.isAtom» (Const.child x (leaf 0)) else leaf 0 else leaf 0).label ≠ 0 then
    GebBoot.«Prelude.some» (GebBoot.«Reader.nameOf» (Const.child x (leaf 0)))
  else GebBoot.«Prelude.none»

theorem paramName_geb (p : Tree) :
    GebBoot.«Modules.paramName» p = gebSigName (Const.child p (leaf 1)) := rfl

/-- The name a parameter's signature binds, read in Geb, is Lean's. -/
theorem gebSigName_sexp (sig : SExp) (hs : Plain sig) :
    gebSigName (sexpTree sig) = encOpt ((sigName sig).map nameTree) := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, sig = RoseTree.node a cs :=
    ⟨sig.label, sig.children, (RoseTree.node_label_children sig).symm⟩
  rw [plain_node] at hs
  unfold gebSigName sigName
  rw [isAtom_sexpTree, isList_sexpTree, RoseTree.label_node, RoseTree.children_node, ite_ofBool]
  cases a with
  | some s =>
    obtain rfl := hs.1 s rfl
    rw [nameOf_node]
    rfl
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.isNone_none]
    rw [← slist, sexpTree_slist, Const.children, RoseTree.children_node]
    simp only [nonEmpty_eq, ite_ofBool]
    cases cs with
    | nil => rfl
    | cons h args =>
      simp only [List.map_cons, List.isEmpty_cons, Bool.not_false, ↓reduceIte]
      rw [TrieMirror.child_eq, RoseTree.children_node, label_leaf, List.getD_cons_zero,
        isAtom_sexpTree]
      obtain ⟨b, ds, rfl⟩ : ∃ b ds, h = RoseTree.node b ds :=
        ⟨h.label, h.children, (RoseTree.node_label_children h).symm⟩
      have hh := (plain_node b ds).mp (hs.2 _ List.mem_cons_self)
      rw [RoseTree.label_node, ite_ofBool]
      cases b with
      | none => rfl
      | some p =>
        obtain rfl := hh.1 p rfl
        rw [nameOf_node]
        rfl

/-- The name a parameter binds, read in Geb, is {name}`Geb.Kernel.paramName?`'s. -/
theorem paramName_eq (cs : List SExp) (hcs : ∀ c ∈ cs, Plain c) :
    GebBoot.«Modules.paramName» (sexpTree (slist cs)) =
      encOpt ((paramName? (slist cs)).map nameTree) := by
  rw [paramName_geb, sexpTree_slist, TrieMirror.child_eq, RoseTree.children_node, label_leaf]
  rcases cs with _ | ⟨a, _ | ⟨sig, rest⟩⟩
  · rfl
  · rfl
  · rw [List.map_cons, List.map_cons, List.getD_cons_succ, List.getD_cons_zero,
      gebSigName_sexp sig (hcs sig (by simp))]
    unfold paramName? sigName slist
    simp only [RoseTree.children_node, List.getElem?_cons_succ, List.getElem?_cons_zero]
    rfl

/-! ## The arguments of named telescopes -/

/-- The fold by which {lit}`zipWith2` pairs the elements of a list, from the last, with those of
another at the same positions. -/
theorem foldr_zipWith2 (f : Tree → Tree → Tree) (ys : List Tree) :
    ∀ (xs : List Tree) (n : ℕ), xs.length ≤ n → n ≤ ys.length →
      Const.foldr (fun x (acc : Tree × List Tree) ↦ (Const.sub acc.1 (leaf 1),
        f x (GebBoot.«Prelude.at» ys (Const.sub acc.1 (leaf 1))) :: acc.2)) (leaf n, []) xs =
        (leaf (n - xs.length), List.zipWith f xs (ys.drop (n - xs.length))) := by
  intro xs
  refine List.rec (fun n _ _ ↦ ?_) (fun x xs ih n hx hy ↦ ?_) xs
  · rw [Const.foldr, List.foldr_nil, List.length_nil, Nat.sub_zero, List.zipWith_nil_left]
  · rw [List.length_cons] at hx
    rw [Const.foldr, List.foldr_cons, ← Const.foldr, ih n (by omega) hy, List.length_cons]
    have hm : n - (xs.length + 1) < ys.length := by omega
    have hd : ys.drop (n - (xs.length + 1)) =
        ys.getD (n - (xs.length + 1)) (leaf 0) :: ys.drop (n - xs.length) := by
      rw [List.drop_eq_getElem_cons hm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm,
        Option.getD_some]
      congr 2
      omega
    dsimp only
    rw [FreeTopos.Agreement.Base.sub_leaf, at_eq, hd, List.zipWith_cons_cons, Nat.sub_sub]

/-- {lit}`zipWith2` pairs the elements of a list with those of another at least as long. -/
theorem zipWith2_eq (f : Tree → Tree → Tree) (xs ys : List Tree) (h : xs.length ≤ ys.length) :
    GebBoot.«Modules.zipWith2» f xs ys = List.zipWith f xs ys := by
  unfold GebBoot.«Modules.zipWith2»
  rw [SerializeMirror.length_eq, foldr_zipWith2 f ys xs xs.length le_rfl h, Nat.sub_self,
    List.drop_zero]

/-- The shape of a parameter as Geb writes it: none for a parameter supplied by one argument,
and the node of the names of its interface's parameters for a named telescope. -/
def shTree (sh : Option (List Ident)) : Tree :=
  encOpt (sh.map fun ns ↦ Const.node (leaf 0) (ns.map nameTree))

/-- The arguments of one parameter, as {name}`Geb.Kernel.telescopeArgs` reads them. -/
def telStep (p : Option (List Ident) × SExp) : Elab (List SExp) :=
  match p.1 with
  | none => pure [p.2]
  | some names =>
    match p.2.label with
    | some n => pure (names.map fun x ↦ atom (n ++ '.' :: x))
    | none =>
      if p.2.children.length == names.length then pure p.2.children
      else throw "a named telescope is supplied by neither a name nor its entries' arguments"

theorem telescopeArgs_lean (shape : Shape) (args : List SExp) :
    telescopeArgs shape args = List.flatten <$> (shape.zip args).mapM telStep := rfl

/-- The result of a reading of S-expressions that may fail, as Geb writes it. -/
def resTree : Elab (List SExp) → Tree
  | .ok l => encOpt (some (Const.node (leaf 0) (l.map sexpTree)))
  | .error _ => encOpt none

/-- The step of the reading of the arguments of named telescopes written in Geb. -/
def telStepG (x r : Tree) : Tree :=
  if (GebBoot.«Prelude.isSome» r).label ≠ 0 then
    let sh := Const.child x (leaf 0)
    let a := Const.child x (leaf 1)
    let rest := Const.children (GebBoot.«Prelude.get» r)
    if (if (GebBoot.«Prelude.isSome» sh).label ≠ 0 then leaf 0 else leaf 1).label ≠ 0 then
      GebBoot.«Prelude.some» (Const.node (leaf 0) (a :: rest))
    else if (GebBoot.«Reader.isAtom» a).label ≠ 0 then
      GebBoot.«Prelude.some» (Const.node (leaf 0) (Const.foldr (fun n acc ↦
        GebBoot.«Modules.atomOf» (GebBoot.«Modules.nameCat» (GebBoot.«Reader.nameOf» a) (leaf 46) n)
          :: acc) rest (Const.children (GebBoot.«Prelude.get» sh))))
    else if (Const.eq (Const.arity a)
        (GebBoot.«Prelude.length» (Const.children (GebBoot.«Prelude.get» sh)))).label ≠ 0 then
      GebBoot.«Prelude.some» (Const.node (leaf 0)
        (GebBoot.«Prelude.append» (Const.children a) rest))
    else GebBoot.«Prelude.none»
  else GebBoot.«Prelude.none»

theorem telescopeArgs_geb (shape args : List Tree) :
    GebBoot.«Modules.telescopeArgs» shape args =
      Const.foldr telStepG (GebBoot.«Prelude.some» (Const.node (leaf 0) []))
        (GebBoot.«Modules.zipWith2» (fun h a ↦ GebBoot.«Reader.node2» (leaf 0) h a) shape args) :=
  rfl

theorem children_encOpt (t : Tree) : Const.children (GebBoot.«Prelude.get» (encOpt (some t))) =
    t.children := by
  rw [get_encOpt, Const.children]

/-- One step of the reading of the arguments of named telescopes written in Geb is Lean's. -/
theorem telStepG_eq (p : Option (List Ident) × SExp) (hp : Plain p.2)
    (r : Elab (List (List SExp))) :
    telStepG (GebBoot.«Reader.node2» (leaf 0) (shTree p.1) (sexpTree p.2))
        (resTree (List.flatten <$> r)) =
      resTree (List.flatten <$> (do let b ← telStep p; let bs ← r; pure (b :: bs))) := by
  obtain ⟨sh, a⟩ := p
  dsimp only at hp
  unfold telStepG
  rw [child_node2_zero, child_node2_one]
  cases r with
  | error e => cases telStep (sh, a) <;> rfl
  | ok l =>
    have hr : resTree (List.flatten <$> Except.ok l) =
        encOpt (some (Const.node (leaf 0) (l.flatten.map sexpTree))) := rfl
    rw [hr]
    dsimp only
    rw [isSome_encOpt, children_encOpt]
    simp only [Option.isSome_some, ite_ofBool, ↓reduceIte, FreeTopos.Agreement.Base.node_leaf,
      RoseTree.children_node]
    unfold shTree telStep
    cases sh with
    | none =>
      simp only [Option.map_none, isSome_encOpt, Option.isSome_none, ite_ofBool,
        Bool.false_eq_true, ↓reduceIte, label_leaf, ne_eq, one_ne_zero, not_false_eq_true]
      rfl
    | some names =>
      simp only [Option.map_some, isSome_encOpt, Option.isSome_some, ite_ofBool, ↓reduceIte,
        get_encOpt, FreeTopos.Agreement.Base.node_leaf]
      rw [Const.children, RoseTree.children_node, label_leaf]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      obtain ⟨b, ds, rfl⟩ : ∃ b ds, a = RoseTree.node b ds :=
        ⟨a.label, a.children, (RoseTree.node_label_children a).symm⟩
      rw [plain_node] at hp
      rw [isAtom_sexpTree, RoseTree.label_node, ite_ofBool, RoseTree.children_node]
      cases b with
      | some n =>
        obtain rfl := hp.1 n rfl
        simp only [Option.isSome_some, ↓reduceIte]
        rw [nameOf_node, Const.foldr]
        have hf : ∀ ns : List Ident, List.foldr (fun x acc ↦ GebBoot.«Modules.atomOf»
            (GebBoot.«Modules.nameCat» (nameTree n) (leaf 46) x) :: acc)
            (l.flatten.map sexpTree) (ns.map nameTree) =
            (ns.map fun x ↦ atom (n ++ '.' :: x)).map sexpTree ++ l.flatten.map sexpTree :=
          fun ns ↦ List.rec rfl (fun x ns ih ↦ by
            rw [List.map_cons, List.foldr_cons, ih, show (46 : ℕ) = '.'.toNat from rfl,
              nameCat_eq, atomOf_eq, outTree_atom]
            rfl) ns
        rw [hf, ← List.map_append]
        rfl
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rw [← slist, arity_slist, SerializeMirror.length_eq, List.length_map, eq_ofBool,
          ite_ofBool, sexpTree_slist, Const.children, RoseTree.children_node,
          SerializeMirror.append_eq]
        cases ds.length == names.length with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          rw [← List.map_append]
          rfl

/-- The reading of the arguments of named telescopes written in Geb agrees with
{name}`Geb.Kernel.telescopeArgs`, at as many arguments as parameters. -/
theorem telescopeArgs_eq (shape : Shape) (args : List SExp) (hlen : shape.length = args.length)
    (hargs : ∀ a ∈ args, Plain a) :
    GebBoot.«Modules.telescopeArgs» (shape.map shTree) (args.map sexpTree) =
      resTree (telescopeArgs shape args) := by
  rw [telescopeArgs_geb, zipWith2_eq _ _ _
    (Nat.le_of_eq (by rw [List.length_map, List.length_map, hlen])),
    List.zipWith_map, telescopeArgs_lean, ← List.map_uncurry_zip_eq_zipWith, Const.foldr]
  have hz : ∀ p ∈ shape.zip args, Plain p.2 := fun p hp ↦ hargs _ (List.of_mem_zip hp).2
  generalize shape.zip args = ps at hz ⊢
  refine List.rec (fun _ ↦ rfl) (fun p ps ih hz ↦ ?_) ps hz
  rw [List.map_cons, List.foldr_cons, ih fun q hq ↦ hz q (List.mem_cons_of_mem _ hq),
    List.mapM_cons]
  exact telStepG_eq p (hz p List.mem_cons_self) _

/-! ## The expansion of named telescopes -/

/-- The forms one form of a module or an interface expands to, with the shapes of its
parameters, as {name}`Geb.Kernel.expandTelescopes` reads them. -/
def teleStep (reg : List (Ident × ModDef)) (e : SExp) : Elab (List SExp × Shape) :=
  if !headedBy "parameter" e then pure ([e], []) else
  match e.children with
  | [_, sig] =>
    match sig.label, sig.children with
    | none, [m, i] =>
      match m.label, i.label with
      | some ms, some is =>
        match reg.lookup is with
        | some (.iface entries) =>
          let names := entries.filterMap fun x ↦
            if headedBy "parameter" x then paramName? x else none
          pure (entries.map (substAtoms (names.map fun x ↦ (x, ms ++ '.' :: x))), [some names])
        | _ => throw s!"the interface {String.ofList is} is not declared"
      | _, _ => pure ([e], [none])
    | _, _ => pure ([e], [none])
  | _ => pure ([e], [none])

/-- The step of {name}`Geb.Kernel.expandTelescopes`. -/
def expandStep (reg : List (Ident × ModDef)) (acc : List SExp × Shape) (e : SExp) :
    Elab (List SExp × Shape) := do
  let plain := (acc.1 ++ [e], acc.2 ++ [none])
  if !headedBy "parameter" e then return (acc.1 ++ [e], acc.2)
  match e.children with
  | [_, sig] =>
    match sig.label, sig.children with
    | none, [m, i] =>
      match m.label, i.label with
      | some ms, some is =>
        match reg.lookup is with
        | some (.iface entries) =>
          let names := entries.filterMap fun x ↦
            if headedBy "parameter" x then paramName? x else none
          let σ := names.map fun x ↦ (x, ms ++ '.' :: x)
          return (acc.1 ++ entries.map (substAtoms σ), acc.2 ++ [some names])
        | _ => throw s!"the interface {String.ofList is} is not declared"
      | _, _ => return plain
    | _, _ => return plain
  | _ => return plain

theorem expandTelescopes_step (reg : List (Ident × ModDef)) (forms : List SExp) :
    expandTelescopes reg forms = forms.foldlM (expandStep reg) ([], []) := rfl

/-- A step of {name}`Geb.Kernel.expandTelescopes` appends the forms and shapes one form expands
to. -/
theorem expandStep_eq (reg : List (Ident × ModDef)) (acc : List SExp × Shape) (e : SExp) :
    expandStep reg acc e = (fun r ↦ (acc.1 ++ r.1, acc.2 ++ r.2)) <$> teleStep reg e := by
  unfold expandStep teleStep
  cases headedBy "parameter" e with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    change pure _ = pure (acc.1 ++ [e], acc.2 ++ [])
    rw [List.append_nil]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    repeat' split
    all_goals rfl

/-- {name}`Geb.Kernel.expandTelescopes` concatenates the forms and shapes each form expands
to. -/
theorem expandTelescopes_eq (reg : List (Ident × ModDef)) (forms : List SExp) :
    expandTelescopes reg forms =
      (fun rs ↦ ((rs.map Prod.fst).flatten, (rs.map Prod.snd).flatten)) <$>
        forms.mapM (teleStep reg) := by
  rw [expandTelescopes_step]
  have key : ∀ (forms : List SExp) (acc : List SExp × Shape),
      forms.foldlM (expandStep reg) acc =
        (fun rs ↦ (acc.1 ++ (rs.map Prod.fst).flatten, acc.2 ++ (rs.map Prod.snd).flatten)) <$>
          forms.mapM (teleStep reg) := by
    intro forms
    refine List.rec (fun acc ↦ ?_) (fun e forms ih acc ↦ ?_) forms
    · change pure acc = pure (acc.1 ++ [], acc.2 ++ [])
      rw [List.append_nil, List.append_nil]
    · rw [List.foldlM_cons, expandStep_eq, List.mapM_cons]
      cases teleStep reg e with
      | error _ => rfl
      | ok r =>
        change forms.foldlM (expandStep reg) (acc.1 ++ r.1, acc.2 ++ r.2) = _
        rw [ih]
        cases forms.mapM (teleStep reg) with
        | error _ => rfl
        | ok rs =>
          change Except.ok (acc.1 ++ r.1 ++ (rs.map Prod.fst).flatten,
              acc.2 ++ r.2 ++ (rs.map Prod.snd).flatten) =
            Except.ok (acc.1 ++ ((r :: rs).map Prod.fst).flatten,
              acc.2 ++ ((r :: rs).map Prod.snd).flatten)
          rw [List.map_cons, List.map_cons, List.flatten_cons, List.flatten_cons,
            List.append_assoc, List.append_assoc]
  exact key forms ([], [])

theorem kwParameter_eq : GebBoot.«Modules.kwParameter» = nameTree "parameter".toList := rfl

/-- A form headed by a keyword, tested in Geb, is {name}`Geb.Kernel.headedBy`'s. -/
theorem headed_eq (k : String) (e : SExp) (he : Plain e) :
    GebBoot.«Modules.headed» (nameTree k.toList) (sexpTree e) = ofBool (headedBy k e) := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, e = RoseTree.node a cs :=
    ⟨e.label, e.children, (RoseTree.node_label_children e).symm⟩
  rw [plain_node] at he
  unfold GebBoot.«Modules.headed» headedBy
  rw [isList_sexpTree, RoseTree.label_node, RoseTree.children_node, ite_ofBool]
  cases a with
  | some s =>
    obtain rfl := he.1 s rfl
    rfl
  | none =>
    simp only [Option.isNone_none, ↓reduceIte]
    rw [← slist, sexpTree_slist, Const.children, RoseTree.children_node, nonEmpty_eq,
      ite_ofBool]
    cases cs with
    | nil => rfl
    | cons c cs =>
      simp only [List.map_cons, List.isEmpty_cons, Bool.not_false, ↓reduceIte]
      rw [TrieMirror.child_eq, RoseTree.children_node, label_leaf, List.getD_cons_zero,
        named_eq]
      rfl

/-- A form without a label is the list of its children. -/
theorem eq_slist {e : SExp} (h : e.label = none) : e = slist e.children := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, e = RoseTree.node a cs :=
    ⟨e.label, e.children, (RoseTree.node_label_children e).symm⟩
  rw [RoseTree.label_node] at h
  rw [h, RoseTree.children_node]
  rfl

/-- A form headed by a keyword has no label. -/
theorem label_of_headedBy {k : String} {e : SExp} (he : Plain e) (h : headedBy k e = true) :
    e.label = none := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, e = RoseTree.node a cs :=
    ⟨e.label, e.children, (RoseTree.node_label_children e).symm⟩
  rw [plain_node] at he
  rw [RoseTree.label_node]
  cases a with
  | none => rfl
  | some s =>
    obtain rfl := he.1 s rfl
    unfold headedBy at h
    rw [RoseTree.children_node] at h
    cases h

/-- The name a parameter binds, read in Geb, is {name}`Geb.Kernel.paramName?`'s, at a form
headed by a keyword. -/
theorem paramName_headed {k : String} {e : SExp} (he : Plain e) (h : headedBy k e = true) :
    GebBoot.«Modules.paramName» (sexpTree e) = encOpt ((paramName? e).map nameTree) := by
  have hl := eq_slist (label_of_headedBy he h)
  rw [hl] at he ⊢
  exact paramName_eq _ ((plain_node _ _).mp he).2

/-- The names the parameters among an interface's entries bind, collected in Geb. -/
theorem names_eq (entries : List SExp) (hent : ∀ x ∈ entries, Plain x) :
    Const.foldr (fun x acc ↦
      if (GebBoot.«Modules.headed» GebBoot.«Modules.kwParameter» x).label ≠ 0 then
        if (GebBoot.«Prelude.isSome» (GebBoot.«Modules.paramName» x)).label ≠ 0 then
          GebBoot.«Prelude.get» (GebBoot.«Modules.paramName» x) :: acc
        else acc
      else acc) [] (entries.map sexpTree) =
      (entries.filterMap fun x ↦ if headedBy "parameter" x then paramName? x else none).map
        nameTree := by
  rw [Const.foldr]
  refine List.rec (fun _ ↦ rfl) (fun x xs ih hx ↦ ?_) entries hent
  have hp := hx x List.mem_cons_self
  rw [List.map_cons, List.foldr_cons, ih fun y hy ↦ hx y (List.mem_cons_of_mem _ hy),
    List.filterMap_cons, kwParameter_eq, headed_eq _ _ hp, ite_ofBool]
  cases hh : headedBy "parameter" x with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    rw [paramName_headed hp hh, isSome_encOpt, ite_ofBool]
    cases paramName? x with
    | none => rfl
    | some n =>
      simp only [Option.map_some, Option.isSome_some, ↓reduceIte, get_encOpt,
        List.map_cons]

/-- The renaming of an interface's parameters under a telescope's name, written in Geb. -/
theorem sigma_eq (m : Ident) (names : List Ident) :
    Const.foldr (fun x acc ↦ GebBoot.«Reader.node2» (leaf 0) x
      (GebBoot.«Modules.nameCat» (nameTree m) (leaf 46) x) :: acc) [] (names.map nameTree) =
      (names.map fun x ↦ (x, m ++ '.' :: x)).map pairTree := by
  rw [Const.foldr]
  refine List.rec rfl (fun x xs ih ↦ ?_) names
  rw [List.map_cons, List.foldr_cons, ih, List.map_cons, List.map_cons, pairTree,
    show (46 : ℕ) = '.'.toNat from rfl, nameCat_eq]

/-- The telescope's name and interface a parameter {lit}`(parameter (m I))` names. -/
def teleSig (e : SExp) : Option (Ident × Ident) :=
  match e.children with
  | [_, sig] =>
    match sig.label, sig.children with
    | none, [m, i] =>
      match m.label, i.label with
      | some ms, some is => some (ms, is)
      | _, _ => none
    | _, _ => none
  | _ => none

/-- The forms a parameter expands to, by the telescope it names. -/
theorem teleStep_sig (reg : List (Ident × ModDef)) {e : SExp}
    (h : headedBy "parameter" e = true) :
    teleStep reg e = match teleSig e with
      | some (ms, is) =>
        match reg.lookup is with
        | some (.iface entries) =>
          let names := entries.filterMap fun x ↦
            if headedBy "parameter" x then paramName? x else none
          pure (entries.map (substAtoms (names.map fun x ↦ (x, ms ++ '.' :: x))), [some names])
        | _ => throw s!"the interface {String.ofList is} is not declared"
      | none => pure ([e], [none]) := by
  unfold teleStep teleSig
  rw [h]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals first | rfl | simp_all

/-- Whether a parameter names a telescope, tested in Geb, and the names it gives. -/
theorem telescopeOf_eq (cs : List SExp) (hcs : ∀ c ∈ cs, Plain c)
    (h : headedBy "parameter" (slist cs) = true) :
    GebBoot.«Modules.telescopeOf» (sexpTree (slist cs)) = ofBool (teleSig (slist cs)).isSome ∧
      ∀ ms is, teleSig (slist cs) = some (ms, is) →
        GebBoot.«Reader.nameOf» (Const.child (Const.child (sexpTree (slist cs)) (leaf 1)) (leaf 0))
          = nameTree ms ∧
        GebBoot.«Reader.nameOf» (Const.child (Const.child (sexpTree (slist cs)) (leaf 1)) (leaf 1))
          = nameTree is := by
  have hs : (slist cs).label = none := rfl
  unfold GebBoot.«Modules.telescopeOf» teleSig
  rw [kwParameter_eq, headed_eq _ _ (plain_slist hcs), h, arity_slist]
  simp only [slist, RoseTree.children_node]
  rcases cs with _ | ⟨a, _ | ⟨sig, _ | ⟨x, rest⟩⟩⟩
  · exact ⟨rfl, fun _ _ h ↦ nomatch h⟩
  · exact ⟨rfl, fun _ _ h ↦ nomatch h⟩
  · have hsig := hcs sig (by simp)
    have hl : sexpTree (RoseTree.node none [a, sig]) = mk 2 ([a, sig].map sexpTree) :=
      sexpTree_slist _
    simp only [hl, TrieMirror.child_eq, RoseTree.children_node, label_leaf]
    simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero,
      List.length_cons, List.length_nil, eq_ofBool, ite_ofBool, ↓reduceIte]
    obtain ⟨b, ds, rfl⟩ : ∃ b ds, sig = RoseTree.node b ds :=
      ⟨sig.label, sig.children, (RoseTree.node_label_children sig).symm⟩
    rw [plain_node] at hsig
    rw [isList_sexpTree, RoseTree.label_node, RoseTree.children_node]
    cases b with
    | some s =>
      obtain rfl := hsig.1 s rfl
      exact ⟨rfl, fun _ _ h ↦ nomatch h⟩
    | none =>
      have hd : sexpTree (RoseTree.node none ds) = mk 2 (ds.map sexpTree) := sexpTree_slist _
      simp only [hd, FreeTopos.Agreement.Base.arity_eq, RoseTree.children_node,
        List.length_map, eq_ofBool]
      simp only [Option.isNone_none, ite_ofBool, ↓reduceIte]
      rcases ds with _ | ⟨m, _ | ⟨i, _ | ⟨y, ys⟩⟩⟩
      · exact ⟨rfl, fun _ _ h ↦ nomatch h⟩
      · exact ⟨rfl, fun _ _ h ↦ nomatch h⟩
      · obtain ⟨bm, dm, rfl⟩ : ∃ b ds, m = RoseTree.node b ds :=
          ⟨m.label, m.children, (RoseTree.node_label_children m).symm⟩
        obtain ⟨bi, di, rfl⟩ : ∃ b ds, i = RoseTree.node b ds :=
          ⟨i.label, i.children, (RoseTree.node_label_children i).symm⟩
        simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero,
          List.length_cons, List.length_nil, isAtom_sexpTree, ite_ofBool, RoseTree.label_node]
        cases bm with
        | none => exact ⟨rfl, fun _ _ h ↦ nomatch h⟩
        | some ms =>
          cases bi with
          | none => exact ⟨rfl, fun _ _ h ↦ nomatch h⟩
          | some is =>
            refine ⟨rfl, fun _ _ h ↦ ?_⟩
            cases h
            exact ⟨nameOf_node _ _, nameOf_node _ _⟩
      · refine ⟨?_, fun _ _ h ↦ nomatch h⟩
        have e2 : (ys.length + 1 + 1 + 1 == 2) = false := beq_false_of_ne (by omega)
        simp only [List.length_cons, e2]
        rfl
  · refine ⟨?_, fun _ _ h ↦ nomatch h⟩
    have e2 : (rest.length + 1 + 1 + 1 == 2) = false := beq_false_of_ne (by omega)
    simp only [List.length_cons, eq_ofBool, e2, ofBool]
    rfl

/-- The forms and the shape a module's parameters expand to, as the Geb expansion builds
them. -/
def xfTree (r : List SExp × Shape) : Tree :=
  GebBoot.«Reader.node2» (leaf 0) (Const.node (leaf 0) (r.1.map sexpTree))
    (Const.node (leaf 0) (r.2.map shTree))

/-- The result of an expansion, as the Geb expansion returns it. -/
def resX : Elab (List SExp × Shape) → Tree
  | .ok r => encOpt (some (xfTree r))
  | .error _ => encOpt none

/-- The interfaces of a registry written in Geb are those of a Lean registry: each interface
Lean finds is found in Geb as a node of label 2 over the node of its entries, and every other
name is found in Geb, if at all, at a node of another label. -/
def IfaceRel (reg : Tree) (R : List (Ident × ModDef)) : Prop :=
  ∀ is : Ident, match R.lookup is with
    | some (.iface entries) =>
      GebBoot.«Trie.find» (nameTree is) reg =
          encOpt (some (Const.node (leaf 2) [Const.node (leaf 0) (entries.map sexpTree)])) ∧
        ∀ x ∈ entries, Plain x
    | _ => GebBoot.«Trie.find» (nameTree is) reg = encOpt none ∨
      ∃ t, GebBoot.«Trie.find» (nameTree is) reg = encOpt (some t) ∧ t.label ≠ 2

/-- The step of the expansion of named telescopes written in Geb. -/
def expandStepG (reg x r : Tree) : Tree :=
  if (GebBoot.«Prelude.isSome» r).label ≠ 0 then
    let fs := Const.children (Const.child (GebBoot.«Prelude.get» r) (leaf 0))
    let sh := Const.children (Const.child (GebBoot.«Prelude.get» r) (leaf 1))
    if (if (GebBoot.«Modules.headed» GebBoot.«Modules.kwParameter» x).label ≠ 0 then leaf 0
        else leaf 1).label ≠ 0 then
      GebBoot.«Prelude.some» (GebBoot.«Reader.node2» (leaf 0) (Const.node (leaf 0) (x :: fs))
        (Const.node (leaf 0) sh))
    else if (GebBoot.«Modules.telescopeOf» x).label ≠ 0 then
      let m := GebBoot.«Reader.nameOf» (Const.child (Const.child x (leaf 1)) (leaf 0))
      let i := GebBoot.«Trie.find»
        (GebBoot.«Reader.nameOf» (Const.child (Const.child x (leaf 1)) (leaf 1))) reg
      if (if (GebBoot.«Prelude.isSome» i).label ≠ 0 then
          Const.eq (Const.label (GebBoot.«Prelude.get» i)) (leaf 2)
        else leaf 0).label ≠ 0 then
        let entries := Const.children (Const.child (GebBoot.«Prelude.get» i) (leaf 0))
        let names := Const.foldr (fun y acc ↦
          if (GebBoot.«Modules.headed» GebBoot.«Modules.kwParameter» y).label ≠ 0 then
            if (GebBoot.«Prelude.isSome» (GebBoot.«Modules.paramName» y)).label ≠ 0 then
              GebBoot.«Prelude.get» (GebBoot.«Modules.paramName» y) :: acc
            else acc
          else acc) [] entries
        let sigma := GebBoot.«Trie.putAll» (Const.foldr (fun y acc ↦
          GebBoot.«Reader.node2» (leaf 0) y (GebBoot.«Modules.nameCat» m (leaf 46) y) :: acc)
          [] names) GebBoot.«Trie.empty»
        GebBoot.«Prelude.some» (GebBoot.«Reader.node2» (leaf 0)
          (Const.node (leaf 0)
            (Const.foldr (fun y acc ↦ GebBoot.«Modules.substAtoms» sigma y :: acc) fs entries))
          (Const.node (leaf 0)
            (GebBoot.«Prelude.some» (Const.node (leaf 0) names) :: sh)))
      else GebBoot.«Prelude.none»
    else
      GebBoot.«Prelude.some» (GebBoot.«Reader.node2» (leaf 0) (Const.node (leaf 0) (x :: fs))
        (Const.node (leaf 0) (GebBoot.«Prelude.none» :: sh)))
  else GebBoot.«Prelude.none»

theorem expandTelescopes_geb (reg : Tree) (forms : List Tree) :
    GebBoot.«Modules.expandTelescopes» reg forms =
      Const.foldr (expandStepG reg) (resX (pure ([], []))) forms :=
  rfl

theorem headedParam_eq (e : SExp) (he : Plain e) :
    GebBoot.«Modules.headed» GebBoot.«Modules.kwParameter» (sexpTree e) =
      ofBool (headedBy "parameter" e) := by
  rw [kwParameter_eq]
  exact headed_eq _ _ he

/-- The test in Geb that a registry entry is an interface fails at an absent entry and at an
entry of another label. -/
theorem ifaceTest_zero (i : Tree)
    (h : i = encOpt none ∨ ∃ t, i = encOpt (some t) ∧ t.label ≠ 2) :
    (if (GebBoot.«Prelude.isSome» i).label ≠ 0 then
        Const.eq (Const.label (GebBoot.«Prelude.get» i)) (leaf 2)
      else leaf 0).label = 0 := by
  rcases h with rfl | ⟨t, rfl, ht⟩
  · rfl
  · rw [isSome_encOpt, get_encOpt, ite_ofBool]
    simp only [Option.isSome_some, ↓reduceIte, Const.label, eq_ofBool, beq_false_of_ne ht]
    rfl

/-- The renaming of an interface's entries written in Geb, onto the forms that follow them. -/
theorem substAll_eq (σ : List (Ident × Ident)) (fs : List Tree) (entries : List SExp)
    (hent : ∀ x ∈ entries, Plain x) :
    Const.foldr (fun y acc ↦ GebBoot.«Modules.substAtoms»
        (GebBoot.«Trie.putAll» (σ.map pairTree) GebBoot.«Trie.empty») y :: acc) fs
        (entries.map sexpTree) =
      (entries.map (substAtoms σ)).map sexpTree ++ fs := by
  rw [Const.foldr]
  refine List.rec (fun _ ↦ rfl) (fun x xs ih hx ↦ ?_) entries hent
  rw [List.map_cons, List.foldr_cons, ih fun y hy ↦ hx y (List.mem_cons_of_mem _ hy),
    substAtoms_eq σ x (hx x List.mem_cons_self)]
  rfl

/-- The forms and the shapes of a list of expansions, concatenated. -/
def flatX (rs : List (List SExp × Shape)) : List SExp × Shape :=
  ((rs.map Prod.fst).flatten, (rs.map Prod.snd).flatten)

/-- One step of the expansion of named telescopes written in Geb is Lean's, at a registry
whose interfaces are Lean's. -/
theorem expandStepG_eq (reg : Tree) (R : List (Ident × ModDef)) (hR : IfaceRel reg R)
    (e : SExp) (he : Plain e) (r : Elab (List (List SExp × Shape))) :
    expandStepG reg (sexpTree e) (resX (flatX <$> r)) =
      resX (flatX <$> (do let x ← teleStep R e; let rs ← r; pure (x :: rs))) := by
  unfold expandStepG
  cases r with
  | error _ => cases teleStep R e <;> rfl
  | ok l =>
    have hr : resX (flatX <$> Except.ok l) = encOpt (some (xfTree (flatX l))) := rfl
    rw [hr]
    dsimp only
    rw [isSome_encOpt, get_encOpt]
    unfold xfTree
    rw [child_node2_zero, child_node2_one]
    simp only [Option.isSome_some, ite_ofBool, ↓reduceIte, Const.children,
      FreeTopos.Agreement.Base.node_leaf, RoseTree.children_node, headedParam_eq e he]
    cases hh : headedBy "parameter" e with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, label_leaf, ne_eq, one_ne_zero,
        not_false_eq_true]
      unfold teleStep
      rw [hh]
      rfl
    | true =>
      simp only [↓reduceIte, label_leaf, ne_eq, not_true_eq_false]
      have hl := eq_slist (label_of_headedBy he hh)
      generalize e.children = cs at hl
      subst hl
      have hcs := ((plain_node _ _).mp he).2
      obtain ⟨ht, hn⟩ := telescopeOf_eq cs hcs hh
      rw [ht, teleStep_sig R hh, ite_ofBool]
      cases hs : teleSig (slist cs) with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rfl
      | some p =>
        obtain ⟨ms, is⟩ := p
        obtain ⟨hm, hi⟩ := hn ms is hs
        simp only [Option.isSome_some, ↓reduceIte]
        rw [hm, hi]
        have hRi := hR is
        revert hRi
        cases R.lookup is with
        | none =>
          intro hRi
          simp only [ifaceTest_zero _ hRi, not_true_eq_false, ↓reduceIte]
          rfl
        | some d => cases d with
          | iface entries =>
            rintro ⟨hf, hent⟩
            have hN := names_eq entries hent
            simp only [ne_eq] at hN
            simp only [hf, isSome_encOpt, get_encOpt, Option.isSome_some, ite_ofBool, ↓reduceIte,
              Const.label, FreeTopos.Agreement.Base.node_leaf, eq_ofBool, RoseTree.label_node,
              beq_self_eq_true, TrieMirror.child_eq, RoseTree.children_node, label_leaf,
              List.getD_cons_zero, hN, sigma_eq, substAll_eq _ _ _ hent]
            rw [← List.map_append]
            rfl
          | _ =>
            intro hRi
            simp only [ifaceTest_zero _ hRi, not_true_eq_false, ↓reduceIte]
            rfl

/-- The expansion of named telescopes written in Geb agrees with
{name}`Geb.Kernel.expandTelescopes`, at a registry whose interfaces are Lean's. -/
theorem expandTelescopesG_eq (reg : Tree) (R : List (Ident × ModDef)) (hR : IfaceRel reg R)
    (forms : List SExp) (hforms : ∀ e ∈ forms, Plain e) :
    GebBoot.«Modules.expandTelescopes» reg (forms.map sexpTree) =
      resX (expandTelescopes R forms) := by
  rw [expandTelescopes_geb, expandTelescopes_eq]
  change _ = resX (flatX <$> forms.mapM (teleStep R))
  rw [Const.foldr]
  refine List.rec (fun _ ↦ rfl) (fun e es ih h ↦ ?_) forms hforms
  rw [List.map_cons, List.foldr_cons, ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy),
    List.mapM_cons]
  exact expandStepG_eq reg R hR e (h e List.mem_cons_self) _

end GebTests.Prototypes.Kernel.ImportMirror

end
