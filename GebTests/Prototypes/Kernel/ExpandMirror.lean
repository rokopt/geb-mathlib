/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebTests.Prototypes.Kernel.ElabMirror

set_option doc.verso true

/-!
# The elaboration of a program's modules written in Geb

The elaboration of a program's modules written in Geb, {lit}`bootstrap/modules.geb`, in the
Lean the bootstrap compiler emits ({lit}`GebBoot`), agrees with
{name}`Geb.Kernel.elabTree` and {name}`Geb.Kernel.instancesOf` in
{lit}`Geb/Prototypes/Kernel/Modules.lean`, on programs whose forms are in the domain
{lit}`Plain`: both bound the depth of nesting by the same count of a program's modules and
declarations with type parameters, and elaborate the forms in turn from the same start at that
depth.

## Main definitions

* {lit}`countStep`, {lit}`gebCountStep` — one step of the count, in Lean and in Geb.
* {lit}`treeOf` — the tree encoding Lean's elaboration of a program.

## Main statements

* {lit}`moduleCount_eq` — the count of modules and declarations with type parameters is Lean's.
* {lit}`elabForms_mirrors` — the elaboration of a program's forms mirrors Lean's.
* {lit}`expandModulesTree_eq` — the tree of the elaboration's result is Lean's, encoded.
* {lit}`expandModules_eq` — the expanded forms are Lean's, encoded.

## Tags

modules, elaboration, agreement, mirror
-/

@[expose] public section

namespace GebTests.Prototypes.Kernel.ExpandMirror

open Geb Geb.Kernel Document GebTests.Prototypes.Kernel.ModulesMirror
  GebTests.Prototypes.Kernel.SerializeMirror GebTests.Prototypes.Kernel.TrieMirror
  GebTests.Prototypes.Kernel.InstancesMirror GebTests.Prototypes.Kernel.StateMirror
  GebTests.Prototypes.Kernel.DeclMirror GebTests.Prototypes.Kernel.ImportMirror
  GebTests.Prototypes.Kernel.StepMirror GebTests.Prototypes.Kernel.ParamMirror
  GebTests.Prototypes.Kernel.TemplateMirror GebTests.Prototypes.Kernel.PolyMirror
  GebTests.Prototypes.Kernel.ElabMirror
open Geb.Kernel.ModulesTests (sexpTree)
open Geb.FreeTopos.Internal.Encode (encOpt)
open scoped FinEnum

/-! ## The depth of nesting -/

/-- One step of {name}`Geb.Kernel.moduleCount`'s count of an S-expression. -/
def countStep (a : Option Ident) (rs : List (SExp × ℕ)) : ℕ :=
  (rs.map Prod.snd).sum + (if a.any (decide <| · = "module".toList) then 1 else 0) +
    if isPolyDecl (rs.map Prod.fst) then 1 else 0

theorem moduleCount_lean (es : List SExp) :
    moduleCount es = (es.map (RoseTree.para countStep)).sum :=
  rfl

/-- One step of the count of a tree written in Geb. -/
def gebCountStep (u : Tree) (rs : List Tree) : Tree :=
  Const.foldr Const.add
    (Const.add
      (if (GebBoot.«Reader.named» u GebBoot.«Modules.kwModule»).label ≠ 0 then leaf 1
        else leaf 0)
      (if (GebBoot.«Modules.isPolyDecl» u).label ≠ 0 then leaf 1 else leaf 0)) rs

theorem moduleCount_geb (ts : List Tree) :
    GebBoot.«Modules.moduleCount» ts =
      Const.foldr (fun t acc ↦ Const.add acc (Const.para gebCountStep t)) (leaf 0) ts :=
  rfl

theorem foldr_add_leaf (k : ℕ) (ns : List ℕ) :
    Const.foldr Const.add (leaf k) (ns.map leaf) = leaf (ns.sum + k) := by
  refine List.rec (by rw [List.map_nil, List.sum_nil, Nat.zero_add]; rfl) (fun n ns ih ↦ ?_) ns
  change Const.add (leaf n) (Const.foldr Const.add (leaf k) (ns.map leaf)) = _
  rw [ih, show Const.add (leaf n) (leaf (ns.sum + k)) = leaf (n + (ns.sum + k)) from rfl,
    List.sum_cons, Nat.add_assoc]

/-- A character of a name counts nothing. -/
theorem gebCount_char (c : ℕ) : Const.para gebCountStep (leaf c) = leaf 0 := by
  rw [show leaf c = RoseTree.node c [] from rfl, Const.para_node]
  unfold gebCountStep GebBoot.«Reader.named» GebBoot.«Modules.isPolyDecl»
  by_cases h1 : c = 1
  · subst h1
    rfl
  · by_cases h2 : c = 2
    · subst h2
      rfl
    · have ha : (GebBoot.«Reader.isAtom» (RoseTree.node c [])).label = 0 := by
        change (Const.eq (leaf c) (leaf 1)).label = 0
        rw [eq_ofBool, beq_false_of_ne h1]
        rfl
      have hl : (GebBoot.«Reader.isList» (RoseTree.node c [])).label = 0 := by
        change (Const.eq (leaf c) (leaf 2)).label = 0
        rw [eq_ofBool, beq_false_of_ne h2]
        rfl
      simp only [ha, hl, ne_eq, not_true_eq_false, ↓reduceIte]
      rfl

theorem foldr_add_zeros {α : Type} (k : ℕ) (l : List α) :
    Const.foldr Const.add (leaf k) (l.map fun _ ↦ leaf 0) = leaf k := by
  refine List.rec rfl (fun a l ih ↦ ?_) l
  change Const.add (leaf 0) (Const.foldr Const.add (leaf k) (l.map fun _ ↦ leaf 0)) = _
  rw [ih, show Const.add (leaf 0) (leaf k) = leaf (0 + k) from rfl, Nat.zero_add]

/-- {lit}`isPolyDecl` written in Geb is {name}`Geb.Kernel.isPolyDecl`. -/
theorem isPolyDecl_eq (cs : List SExp) :
    GebBoot.«Modules.isPolyDecl» (sexpTree (slist cs)) = ofBool (isPolyDecl cs) := by
  unfold GebBoot.«Modules.isPolyDecl»
  rw [isList_sexpTree, label_slist, arity_slist]
  rcases cs with _ | ⟨kw, _ | ⟨x, rest⟩⟩
  · rfl
  · rfl
  · rw [child_eq, child_eq, sexpTree_slist, RoseTree.children_node]
    simp only [Option.isNone_none, ite_ofBool, ↓reduceIte, lt_ofBool, List.length_cons,
      label_leaf, List.map_cons, List.getD_cons_zero, List.getD_cons_succ, isList_sexpTree,
      kwDef_eq, kwDefn_eq, kwData_eq, named_eq, or_ofBool]
    rw [show decide (1 < rest.length + 1 + 1) = true from decide_eq_true (by omega)]
    unfold isPolyDecl
    dsimp only
    generalize (RoseTree.label x).isNone = b
    cases b
    · rfl
    · simp only [Bool.or_assoc, ↓reduceIte, Bool.true_and]

/-- The count of an S-expression in the domain {lit}`Plain` written in Geb is Lean's. -/
theorem gebCount (e : SExp) (he : Plain e) :
    Const.para gebCountStep (sexpTree e) = leaf (RoseTree.para countStep e) := by
  revert he
  refine RoseTree.ind (P := fun e ↦ Plain e →
    Const.para gebCountStep (sexpTree e) = leaf (RoseTree.para countStep e))
    (fun a cs ih he ↦ ?_) e
  rw [plain_node] at he
  rw [RoseTree.para_node]
  cases a with
  | some s =>
    obtain rfl := he.1 s rfl
    have ha : RoseTree.node 1 (s.map fun c ↦ leaf c.toNat) = sexpTree (atom s) :=
      (sexpTree_atom s).symm
    rw [← atom, sexpTree_atom, Const.para_node, ha, List.map_map,
      show (Const.para gebCountStep ∘ fun c : Char ↦ leaf c.toNat) = fun _ ↦ leaf 0 from
        funext fun c ↦ gebCount_char c.toNat]
    unfold gebCountStep GebBoot.«Modules.isPolyDecl»
    rw [kwModule_eq, named_eq, isList_sexpTree, label_atom,
      show isKw (atom s) "module" = decide (s = "module".toList) from rfl]
    simp only [Option.isNone_some, label_ofBool, Bool.false_eq_true, ↓reduceIte, ne_eq,
      not_true_eq_false, label_leaf, countStep, List.map_nil, List.sum_nil,
      Option.any_some]
    by_cases h : s = "module".toList
    · simp only [h, decide_true, ite_true]
      exact foldr_add_zeros 1 _
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      exact foldr_add_zeros 0 s
  | none =>
    have hl : RoseTree.node 2 (cs.map sexpTree) = sexpTree (slist cs) := (sexpTree_slist cs).symm
    have hm : (cs.map sexpTree).map (Const.para gebCountStep) =
        (cs.map (RoseTree.para countStep)).map leaf := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun c hc ↦ ih c hc (he.2 c hc)
    have hs : (cs.map fun c ↦ (c, RoseTree.para countStep c)).map Prod.snd =
        cs.map (RoseTree.para countStep) := by
      rw [List.map_map]
      rfl
    have hf : (cs.map fun c ↦ (c, RoseTree.para countStep c)).map Prod.fst = cs := by
      rw [List.map_map]
      exact List.map_id' cs
    rw [← slist, sexpTree_slist, Const.para_node, hl, hm]
    unfold gebCountStep
    rw [countStep, kwModule_eq, named_eq, isPolyDecl_eq, hs, hf,
      show isKw (slist cs) "module" = false from rfl]
    cases isPolyDecl cs
    · exact foldr_add_leaf 0 _
    · exact foldr_add_leaf 1 _

/-- The depth of nesting written in Geb is Lean's. -/
theorem moduleCount_eq (es : List SExp) (hes : ∀ e ∈ es, Plain e) :
    GebBoot.«Modules.moduleCount» (es.map sexpTree) = leaf (moduleCount es) := by
  rw [moduleCount_geb, moduleCount_lean]
  revert hes
  refine List.rec (fun _ ↦ rfl) (fun e es ih hes ↦ ?_) es
  change Const.add (Const.foldr (fun t acc ↦ Const.add acc (Const.para gebCountStep t)) (leaf 0)
    (es.map sexpTree)) (Const.para gebCountStep (sexpTree e)) = _
  rw [ih fun c hc ↦ hes c (List.mem_cons_of_mem _ hc), gebCount e (hes e List.mem_cons_self),
    List.map_cons, List.sum_cons, Nat.add_comm]
  rfl

/-! ## The forms of a program -/

/-- The state before a program written in Geb holds Lean's. -/
theorem stStart_rel : StRel RegRel ModsRel GebBoot.«Modules.stStart» {} := by
  refine ⟨rfl, fun x ↦ find_empty _, rfl, fun x ↦ find_empty _, rfl, rfl, rfl, ?_⟩
  refine ⟨⟨fun x ↦ rfl, fun x ref h ↦ (nomatch h)⟩, ⟨fun x _ ↦ rfl, fun x d h ↦ (nomatch h)⟩,
    fun i ↦ ?_, fun x ↦ ?_, rfl, rfl, fun q h ↦ (nomatch h)⟩
  · change GebBoot.«Prelude.isSome» (GebBoot.«Trie.find» _ GebBoot.«Trie.empty») = _
    rw [find_empty]
    rfl
  · change GebBoot.«Trie.find» _ GebBoot.«Trie.empty» = _
    rw [find_empty]
    rfl

/-- The state before a program satisfies {name}`DeclsOk`. -/
theorem declsOk_start : DeclsOk {} := by
  unfold DeclsOk
  refine ⟨fun q d h ↦ (nomatch h), fun q d h ↦ (nomatch h), fun q h ↦ ?_⟩
  obtain ⟨_, _, h, -⟩ := h
  exact nomatch h

/-- The forms of a program in the domain {lit}`Plain` elaborated written in Geb mirror
{name}`Geb.Kernel.elabForms`. -/
theorem elabForms_mirrors (es : List SExp) (hes : ∀ e ∈ es, Plain e) :
    Mirrors (fun s a ↦ StRel RegRel ModsRel s a ∧ DeclsOk a)
      (GebBoot.«Modules.elabForms»
        (GebBoot.«Modules.elabAt» (Const.add (GebBoot.«Modules.moduleCount» (es.map sexpTree))
          (leaf 1))) (Const.node (leaf 0) []) GebBoot.«Modules.stStart» (es.map sexpTree))
      (elabForms es) := by
  rw [moduleCount_eq es hes, show Const.add (leaf (moduleCount es)) (leaf 1) =
    leaf (moduleCount es + 1) from rfl, elabForms_eq]
  exact mirrors_foldl_fail _ sexpTree _ (elabAt (moduleCount es + 1) []) es (fun _ _ h ↦ h.1.ok)
    (fun c hc s st h ↦ (elabAt_mirrors _).1 [] c (hes c hc) s st h.1 h.2)
    (fun s b hs ↦ gebElabAt_fail _ _ s b hs) _ _ ⟨stStart_rel, declsOk_start⟩

/-! ## A program -/

/-- What the elaboration of a program's modules written in Geb gives, computed in Lean: the node
of the forms elaborated, of the tree of modules, the root block last, and of the instances of
modules with parameters written outside a form {lit}`(%generic …)`, when the modules
elaborate. -/
def treeOf (es : List SExp) : Option Tree :=
  (elabTree es).toOption.map fun (fs, mods) ↦
    Const.node (leaf 0) [Const.node (leaf 0) (fs.map sexpTree),
      Const.node (leaf 0) (mods.map modTree),
      Const.node (leaf 0) ((instancesOf es).map sexpTree)]

/-- The elaboration of a program's modules written in Geb is Lean's, on a program whose forms
are in the domain {lit}`Plain`. -/
theorem expandModulesTree_eq (es : List SExp) (hes : ∀ e ∈ es, Plain e) :
    GebBoot.«Modules.expandModulesTree» (es.map sexpTree) = encOpt (treeOf es) := by
  have hm := elabForms_mirrors es hes
  unfold GebBoot.«Modules.expandModulesTree»
  dsimp only
  generalize GebBoot.«Modules.elabForms» _ _ _ _ = s at hm ⊢
  unfold treeOf instancesOf elabTree
  cases hr : elabForms es with
  | error e =>
    rw [hr] at hm
    change s.1 = leaf 0 at hm
    rw [hm]
    rfl
  | ok st =>
    rw [hr] at hm
    obtain ⟨hok, h, -⟩ := hm
    have hmods : GebBoot.«Modules.stMods» s = (st.mods.map modTree).reverse := h.mods
    rw [hok, h.ex, nonEmpty_eq, List.isEmpty_map, h.out, h.mem, hmods, h.px.found]
    rw [ok_bind]
    cases he : st.exports.isEmpty
    · rfl
    · simp only [label_leaf, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, Bool.not_true,
        label_ofBool, Bool.false_eq_true, not_true_eq_false]
      have hc : Const.children (Const.node (leaf 0) (st.instances.map sexpTree).reverse) =
          (st.instances.map sexpTree).reverse := children_mk 0 _
      unfold GebBoot.«Modules.modNode»
      simp only [reverse_eq, hc, List.reverse_reverse, List.reverse_cons]
      change _ = encOpt (some (Const.node (leaf 0) [Const.node (leaf 0) (st.out.map sexpTree),
        Const.node (leaf 0) ((st.mods ++ [(⟨[], st.members, []⟩ : ModNode)]).map modTree),
        Const.node (leaf 0) (st.instances.map sexpTree)]))
      rw [List.map_append]
      rfl

/-- The forms of a program with its modules elaborated written in Geb are
{name}`Geb.Kernel.expandModules`'s, on a program whose forms are in the domain {lit}`Plain`. -/
theorem expandModules_eq (es : List SExp) (hes : ∀ e ∈ es, Plain e) :
    GebBoot.«Modules.expandModules» (es.map sexpTree) =
      encOpt ((expandModules es).map fun fs ↦ Const.node (leaf 0) (fs.map sexpTree)) := by
  unfold GebBoot.«Modules.expandModules»
  dsimp only
  rw [expandModulesTree_eq es hes]
  unfold treeOf expandModules elabModules
  cases elabTree es with
  | error e => rfl
  | ok r =>
    obtain ⟨fs, mods⟩ := r
    change (if (GebBoot.«Prelude.isSome» (encOpt (some (Const.node (leaf 0)
        [Const.node (leaf 0) (fs.map sexpTree), Const.node (leaf 0) (mods.map modTree),
          Const.node (leaf 0) ((instancesOf es).map sexpTree)])))).label ≠ 0 then
      GebBoot.«Prelude.some» (Const.child (GebBoot.«Prelude.get» (encOpt (some (Const.node
        (leaf 0) [Const.node (leaf 0) (fs.map sexpTree), Const.node (leaf 0) (mods.map modTree),
          Const.node (leaf 0) ((instancesOf es).map sexpTree)])))) (leaf 0))
      else GebBoot.«Prelude.none») = encOpt (some (Const.node (leaf 0) (fs.map sexpTree)))
    rw [isSome_encOpt, get_encOpt, child_eq]
    simp only [Option.isSome_some, label_ofBool, ↓reduceIte, ne_eq, one_ne_zero,
      not_false_eq_true, label_leaf]
    rfl

end GebTests.Prototypes.Kernel.ExpandMirror

end
