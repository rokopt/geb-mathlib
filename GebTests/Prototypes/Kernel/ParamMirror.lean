/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebTests.Prototypes.Kernel.StepMirror

set_option doc.verso true

/-!
# The parameters of a module bound at an instance, written in Geb

The binding of a template's parameters to an import's arguments, the instance it yields, the
certificates the import supplies and the template's instance at opaque arguments, in the
elaboration of modules written in Geb, {lit}`bootstrap/modules.geb`, in the Lean the bootstrap
compiler emits ({lit}`GebBoot`), agree with their Lean counterparts
{name}`Geb.Kernel.bindParam`, {name}`Geb.Kernel.instantiate`, {name}`Geb.Kernel.certificates`
and {name}`Geb.Kernel.genericOf` in {lit}`Geb/Prototypes/Kernel/Modules.lean`.

## Main statements

* {lit}`certName_eq` — the name a certificate argument denotes.
* {lit}`paramVars_eq` — the fresh variables of an operation parameter's argument types.
* {lit}`bindParam_mirrors` — the binding of a parameter mirrors Lean's.
* {lit}`bindFold_mirrors` — the binding of a template's parameters mirrors Lean's.
* {lit}`instantiate_mirrors` — a template's instance mirrors Lean's.
* {lit}`certificates_eq` — the certificates an import supplies.
* {lit}`genericDecls_eq` — the declarations of a template's fresh arguments.
* {lit}`instantiate_illFormed` — a template's instance fails at a parameter
  {name}`Geb.Kernel.bindParam` rejects.
* {lit}`genericOf_eq_encOpt` — a template's instance at opaque arguments is Lean's.

## Tags

modules, parameters, instances, opaque arguments, agreement, mirror
-/

@[expose] public section

namespace GebTests.Prototypes.Kernel.ParamMirror

open Geb Geb.Kernel Document GebTests.Prototypes.Kernel.ModulesMirror
  GebTests.Prototypes.Kernel.SerializeMirror GebTests.Prototypes.Kernel.TrieMirror
  GebTests.Prototypes.Kernel.InstancesMirror GebTests.Prototypes.Kernel.StateMirror
  GebTests.Prototypes.Kernel.DeclMirror GebTests.Prototypes.Kernel.ImportMirror
  GebTests.Prototypes.Kernel.StepMirror
open Geb.Kernel.ModulesTests (sexpTree)
open Geb.FreeTopos.Internal.Encode (encOpt)

/-! ## Names -/

/-- The name a certificate argument denotes, written in Geb, is {name}`Geb.Kernel.certName`'s. -/
theorem certName_eq {vis : Tree} {V : Visible} (hV : VisRel vis V) (s : Ident) :
    GebBoot.«Modules.certName» vis (nameTree s) = nameTree (certName V s) := by
  change (if (GebBoot.«Prelude.isSome» (GebBoot.«Trie.find» (nameTree s) vis)).label ≠ 0 then _
    else _) = _
  rw [hV, isSome_encOpt, certName]
  cases V.lookup s with
  | none => rfl
  | some v => exact get_encOpt _

/-- The fold by which {lit}`paramVars` numbers the elements of a list, from the last. -/
theorem foldr_count (g : Tree → Tree) :
    ∀ (xs : List Tree) (n : ℕ), xs.length ≤ n →
      Const.foldr (fun _ (acc : Tree × List Tree) ↦ (Const.sub acc.1 (leaf 1),
        g (Const.sub acc.1 (leaf 1)) :: acc.2)) (leaf n, []) xs =
        (leaf (n - xs.length), (List.range' (n - xs.length) xs.length).map fun i ↦ g (leaf i)) := by
  intro xs
  refine List.rec (fun n _ ↦ ?_) (fun x xs ih n hx ↦ ?_) xs
  · rw [Const.foldr, List.foldr_nil, List.length_nil, Nat.sub_zero]
    rfl
  · rw [List.length_cons] at hx
    rw [Const.foldr, List.foldr_cons, ← Const.foldr, ih n (by omega), List.length_cons]
    dsimp only
    rw [FreeTopos.Agreement.Base.sub_leaf, List.range'_succ, List.map_cons, Nat.sub_sub,
      show n - (xs.length + 1) + 1 = n - xs.length by omega]

/-- The variable of an operation parameter's argument at a position. -/
def paramVar (i : ℕ) : Ident := '%' :: 'm' :: Csexp.decOf i

/-- The fresh variables of an operation parameter's argument types written in Geb are
{name}`Geb.Kernel.bindParam`'s. -/
theorem paramVars_eq (xs : List SExp) :
    GebBoot.«Modules.paramVars» (xs.map sexpTree) =
      (xs.zipIdx.map fun (_, i) ↦ paramVar i).map fun v ↦ sexpTree (atom v) := by
  unfold GebBoot.«Modules.paramVars»
  rw [SerializeMirror.length_eq, foldr_count _ _ _ le_rfl, Nat.sub_self, List.length_map,
    List.zipIdx_eq_zip_range', List.map_map,
    show ((fun v ↦ sexpTree (atom v)) ∘ fun x : SExp × ℕ ↦ match x with | (_, i) => paramVar i) =
      (fun i ↦ sexpTree (atom (paramVar i))) ∘ Prod.snd from rfl,
    ← List.map_map, List.map_snd_zip (by rw [List.length_range'])]
  refine List.map_congr_left fun i _ ↦ ?_
  rw [sexpTree_atom]
  change Const.node (leaf 1) (leaf 37 :: leaf 109 :: GebBoot.«Typing.decimalChars» (leaf i)) = _
  rw [decimalChars_eq]
  rfl

theorem outTree_none (cs : List SExp) : outTree (RoseTree.node none cs) = mk 2 (cs.map outTree) :=
  outTree_slist cs

theorem label_ofBool (b : Bool) : (ofBool b).label = if b then 1 else 0 := rfl

/-- The binders written in Geb of an operation parameter's argument types are
{name}`Geb.Kernel.bindParam`'s. -/
theorem zipBind_eq {vis pl : Tree} {V : Visible} {P : Polys} (hV : VisRel vis V)
    (hP : PolyRel pl P) (as : List SExp) (has : ∀ A ∈ as, Plain A) (vs : List Ident) :
    List.zipWith (fun x y ↦ GebBoot.«Modules.mkList» [y, GebBoot.«Modules.rename» vis pl x (leaf 1)
        []]) (as.map sexpTree) (vs.map fun v ↦ sexpTree (atom v)) =
      ((as.zip vs).map fun x ↦ RoseTree.node none [atom x.2, rename V P x.1 .type []]).map
        outTree := by
  revert has vs
  refine List.rec (fun _ _ ↦ rfl) (fun A as ih has vs ↦ ?_) as
  cases vs with
  | nil => rfl
  | cons v vs =>
    rw [List.map_cons, List.map_cons, List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons,
      List.map_cons, ih (fun B hB ↦ has B (List.mem_cons_of_mem _ hB)) vs,
      show GebBoot.«Modules.rename» vis pl (sexpTree A) (leaf 1) [] =
        outTree (rename V P A .type []) from
        rename_tree hV hP A (has A List.mem_cons_self) .type (by decide) [],
      ← outTree_atom]
    exact congrArg (· :: _) (mkList_eq [atom v, _])

/-! ## Binding a parameter -/

/-- A name declared and a form emitted after it, written in Geb, mirror Lean's, where the
form's uses name declarations. -/
theorem declEmit_mirrors {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {grec : Tree → ModSt → Tree → ModSt} {lrec : ElabK}
    {s : ModSt} {st : ElabState} (hc : EmitCtx RR MR grec lrec s st) (x fl : Ident)
    (form : SExp) (hU : UsesIn (Declared st) form) (mem : List Member) :
    Mirrors (UseRel RR MR st)
      (GebBoot.«Modules.emitForm» grec (GebBoot.«Modules.declare» s (nameTree x) (nameTree fl))
        (outTree form) ((mem.map memTree).reverse))
      (declare st x fl >>= fun st' ↦ emitForm lrec st' form mem) := by
  refine mirrors_bind (fun s' ↦ GebBoot.«Modules.emitForm» grec s' (outTree form)
    ((mem.map memTree).reverse)) (declare_mirrors hc.rel x fl) (fun s' st' hx _ h' ↦ ?_)
    (fun s' hs' ↦ by rw [emitForm_fail grec s' hs']; exact hs')
  obtain ⟨hp, hd, ha⟩ := declare_keeps hx
  have hc' := hc.transfer h' hp hd ha
  have hD : Declared st' = Declared st := by
    funext q
    unfold Declared
    rw [hp, hd]
  rw [← useRel_congr hp hd]
  exact emitForm_mirrors' grec lrec h' hc'.uses hc'.abbrs form (hD ▸ hU) mem

/-- The declaration of a name written in Geb mirrors Lean's, keeping the names declared with
type parameters and their declarations. -/
theorem mirrors_use_of_st {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {s s' : ModSt} {st : ElabState} (h : StRel RR MR s st)
    (x fl : Ident) (hs : s' = GebBoot.«Modules.declare» s (nameTree x) (nameTree fl)) :
    Mirrors (UseRel RR MR st) s' (declare st x fl) := by
  have hm := declare_mirrors h x fl
  rw [← hs] at hm
  cases hx : declare st x fl with
  | error e => rw [hx] at hm; exact hm
  | ok st' =>
    rw [hx] at hm
    obtain ⟨hp, hd, -⟩ := declare_keeps hx
    exact ⟨hm.1, hm.2, hp, hd⟩

/-- The binding written in Geb of a sort parameter. -/
theorem bindParam_atom (grec : Tree → ModSt → Tree → ModSt) (inst imp : Tree) {s : ModSt}
    (hok : s.1 = leaf 1) (p0 : SExp) (x : Ident) (arg : Tree) :
    GebBoot.«Modules.bindParam» grec inst imp s (sexpTree (slist [p0, atom x])) arg =
      GebBoot.«Modules.emitForm» grec
        (GebBoot.«Modules.declare» s (nameTree x) (GebBoot.«Modules.qualify» inst (nameTree x)))
        (GebBoot.«Modules.mkList» [GebBoot.«Modules.aDeftypeM»,
          GebBoot.«Modules.atomOf» (GebBoot.«Modules.qualify» inst (nameTree x)),
          GebBoot.«Modules.rename» imp (GebBoot.«Modules.stPolys» s) arg (leaf 1) []]) [] := by
  unfold GebBoot.«Modules.bindParam»
  rw [hok, arity_slist]
  rw [show Const.child (sexpTree (slist [p0, atom x])) (leaf 1) = sexpTree (atom x) from rfl]
  simp only [List.length_cons, List.length_nil, eq_ofBool, isList_sexpTree, isAtom_sexpTree,
    label_atom, nameOf_atom, ite_ofBool, Option.isNone_some, Option.isSome_some, label_leaf,
    ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte, single_eq, Nat.zero_add, Nat.reduceAdd,
    Nat.reduceBEq, Bool.false_eq_true, not_true_eq_false]

/-- The binding written in Geb of a certificate parameter. -/
theorem bindParam_cert (grec : Tree → ModSt → Tree → ModSt) (inst imp : Tree) {s : ModSt}
    (hok : s.1 = leaf 1) (p0 h P arg : SExp) :
    GebBoot.«Modules.bindParam» grec inst imp s (sexpTree (slist [p0, slist [h, P]]))
        (sexpTree arg) =
      if (h.label.isSome && !P.label.isSome && arg.label.isSome) = true then
        GebBoot.«Modules.declare» s (GebBoot.«Reader.nameOf» (sexpTree h))
          (GebBoot.«Modules.certName» imp (GebBoot.«Reader.nameOf» (sexpTree arg)))
      else GebBoot.«Modules.stFail» := by
  unfold GebBoot.«Modules.bindParam»
  rw [hok, arity_slist]
  simp only [List.length_cons, List.length_nil, eq_ofBool, isList_sexpTree, isAtom_sexpTree,
    ite_ofBool, label_slist, Option.isNone_none, label_leaf, ne_eq, Nat.one_ne_zero,
    not_false_eq_true, ↓reduceIte, Nat.zero_add, Nat.reduceAdd, Nat.reduceBEq, Bool.false_eq_true,
    not_true_eq_false, arity_slist,
    show Const.child (sexpTree (slist [p0, slist [h, P]])) (leaf 1) = sexpTree (slist [h, P])
      from rfl,
    show Const.child (sexpTree (slist [h, P])) (leaf 0) = sexpTree h from rfl,
    show Const.child (sexpTree (slist [h, P])) (leaf 1) = sexpTree P from rfl]
  cases h.label.isSome <;> cases P.label.isSome <;> cases arg.label.isSome <;> rfl

/-- The binding written in Geb of a list parameter of neither two nor three elements fails. -/
theorem bindParam_other (grec : Tree → ModSt → Tree → ModSt) (inst imp : Tree) {s : ModSt}
    (hok : s.1.label ≠ 0) (p0 : SExp) (ds : List SExp) (h2 : (ds.length == 2) = false)
    (h3 : (ds.length == 3) = false) (arg : Tree) :
    GebBoot.«Modules.bindParam» grec inst imp s (sexpTree (slist [p0, slist ds])) arg =
      GebBoot.«Modules.stFail» := by
  unfold GebBoot.«Modules.bindParam»
  rw [ite_eq_left_of_eq_true _ _ (eq_true hok), arity_slist]
  simp only [List.length_cons, List.length_nil, eq_ofBool, isList_sexpTree, isAtom_sexpTree,
    ite_ofBool, label_slist, Option.isNone_none, Option.isSome_none, label_leaf, ne_eq,
    ↓reduceIte, Nat.zero_add, Nat.reduceAdd, Nat.reduceBEq,
    Bool.false_eq_true, not_true_eq_false, arity_slist, h2, h3,
    show Const.child (sexpTree (slist [p0, slist ds])) (leaf 1) = sexpTree (slist ds) from rfl]

/-- The binding written in Geb of an operation parameter whose name is not an atom or whose
argument types are not a list fails. -/
theorem bindParam_opFail (grec : Tree → ModSt → Tree → ModSt) (inst imp : Tree) {s : ModSt}
    (hok : s.1.label ≠ 0) (p0 x args res : SExp)
    (hx : (x.label.isSome && args.label.isNone) = false) (arg : Tree) :
    GebBoot.«Modules.bindParam» grec inst imp s (sexpTree (slist [p0, slist [x, args, res]])) arg =
      GebBoot.«Modules.stFail» := by
  unfold GebBoot.«Modules.bindParam»
  rw [ite_eq_left_of_eq_true _ _ (eq_true hok), arity_slist]
  simp only [List.length_cons, List.length_nil, eq_ofBool, isList_sexpTree, isAtom_sexpTree,
    ite_ofBool, label_slist, Option.isNone_none, Option.isSome_none, ne_eq,
    ↓reduceIte, Nat.zero_add, Nat.reduceAdd, Nat.reduceBEq,
    Bool.false_eq_true, arity_slist,
    show Const.child (sexpTree (slist [p0, slist [x, args, res]])) (leaf 1) =
      sexpTree (slist [x, args, res]) from rfl,
    show Const.child (sexpTree (slist [x, args, res])) (leaf 0) = sexpTree x from rfl,
    show Const.child (sexpTree (slist [x, args, res])) (leaf 1) = sexpTree args from rfl]
  revert hx
  cases x.label.isSome <;> cases args.label.isNone <;> intro hx <;> first | rfl | exact nomatch hx

/-- The binding written in Geb of a parameter that is not a pair fails. -/
theorem bindParam_len (grec : Tree → ModSt → Tree → ModSt) (inst imp : Tree) {s : ModSt}
    (hok : s.1.label ≠ 0) (cs : List SExp) (hl : cs.length ≠ 2) (arg : Tree) :
    GebBoot.«Modules.bindParam» grec inst imp s (sexpTree (slist cs)) arg =
      GebBoot.«Modules.stFail» := by
  unfold GebBoot.«Modules.bindParam»
  rw [ite_eq_left_of_eq_true _ _ (eq_true hok), arity_slist, eq_ofBool]
  cases h : (cs.length == 2)
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h) hl

/-- A state written in Geb equal to one that mirrors a result of Lean mirrors it. -/
theorem mirrors_congr {α : Type} {R : ModSt → α → Prop} {s s' : ModSt} {e : Elab α}
    (h : s = s') (m : Mirrors R s' e) : Mirrors R s e :=
  h ▸ m

/-- The binding of a parameter written in Geb mirrors {name}`Geb.Kernel.bindParam`, at a
parameter that is a list and an argument as the reader writes them. -/
theorem bindParam_mirrors {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {grec : Tree → ModSt → Tree → ModSt} {lrec : ElabK}
    {s : ModSt} {st : ElabState} (hc : EmitCtx RR MR grec lrec s st) {imp : Tree} {I : Visible}
    (hI : VisRel imp I) (inst : Ident) (cs : List SExp) (hcs : ∀ c ∈ cs, Plain c) (arg : SExp)
    (ha : Plain arg) :
    Mirrors (UseRel RR MR st)
      (GebBoot.«Modules.bindParam» grec (nameTree inst) imp s (sexpTree (slist cs))
        (sexpTree arg))
      (bindParam lrec inst I st (slist cs) arg) := by
  have hfail : ∀ e : String,
      Mirrors (UseRel RR MR st) GebBoot.«Modules.stFail» (.error e : Elab ElabState) :=
    fun _ ↦ rfl
  have hok := hc.rel.ok
  have hok' : s.1.label ≠ 0 := by rw [hok]; exact Nat.one_ne_zero
  unfold bindParam
  rcases cs with _ | ⟨p0, _ | ⟨sig, _ | ⟨c3, cs⟩⟩⟩
  · rw [bindParam_len grec _ imp hok' _ (by rw [List.length_nil]; decide)]
    exact hfail _
  · rw [bindParam_len grec _ imp hok' _ (by rw [List.length_singleton]; decide)]
    exact hfail _
  · have hsig := hcs sig (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨a, ds, rfl⟩ : ∃ a ds, sig = RoseTree.node a ds :=
      ⟨_, _, (RoseTree.node_label_children sig).symm⟩
    rw [plain_node] at hsig
    rcases a with _ | x
    · rcases ds with _ | ⟨h, _ | ⟨P, _ | ⟨res, _ | ⟨w, ds⟩⟩⟩⟩
      · rw [show RoseTree.node none [] = slist [] from rfl,
          bindParam_other grec _ imp hok' p0 _ rfl rfl]
        exact hfail _
      · rw [show RoseTree.node none [h] = slist [h] from rfl,
          bindParam_other grec _ imp hok' p0 _ rfl rfl]
        exact hfail _
      · rw [show RoseTree.node none [h, P] = slist [h, P] from rfl, bindParam_cert grec _ imp hok]
        simp only [slist, RoseTree.children_node, RoseTree.label_node]
        have hh := hsig.2 h List.mem_cons_self
        obtain ⟨ah, chs, rfl⟩ : ∃ a cs, h = RoseTree.node a cs :=
          ⟨_, _, (RoseTree.node_label_children h).symm⟩
        rcases ah with _ | hs
        · exact hfail _
        rw [((plain_node _ _).mp hh).1 hs rfl, ← atom, nameOf_atom]
        cases hPl : P.label with
        | some _ =>
          exact hfail _
        | none =>
          obtain ⟨aa, cas, rfl⟩ : ∃ a cs, arg = RoseTree.node a cs :=
            ⟨_, _, (RoseTree.node_label_children arg).symm⟩
          rcases aa with _ | c
          · exact hfail _
          rw [((plain_node _ _).mp ha).1 c rfl, ← atom, nameOf_atom]
          refine mirrors_use_of_st hc.rel hs (certName I c) ?_
          rw [certName_eq hI]
          rfl
      · rw [show RoseTree.node none [h, P, res] = slist [h, P, res] from rfl]
        have hh := hsig.2 h List.mem_cons_self
        have hP := hsig.2 P (List.mem_cons_of_mem _ List.mem_cons_self)
        have hr := hsig.2 res (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        obtain ⟨ah, chs, rfl⟩ : ∃ a cs, h = RoseTree.node a cs :=
          ⟨_, _, (RoseTree.node_label_children h).symm⟩
        obtain ⟨aP, as, rfl⟩ : ∃ a cs, P = RoseTree.node a cs :=
          ⟨_, _, (RoseTree.node_label_children P).symm⟩
        rcases ah with _ | xn
        · rw [bindParam_opFail grec _ imp hok' _ _ _ _ rfl]
          simp only [slist, RoseTree.children_node, RoseTree.label_node]
          exact hfail _
        rcases aP with _ | pn
        swap
        · rw [bindParam_opFail grec _ imp hok' _ _ _ _ rfl]
          simp only [slist, RoseTree.children_node, RoseTree.label_node]
          exact hfail _
        rw [((plain_node _ _).mp hh).1 xn rfl, ← atom]
        simp only [slist, RoseTree.children_node, RoseTree.label_node]
        refine mirrors_congr ?_ (declEmit_mirrors hc xn (qualify inst xn) _ ?_
          [.decl (qualify inst xn)])
        · have harg : GebBoot.«Modules.rename» imp (GebBoot.«Modules.stPolys» s) (sexpTree arg)
              (leaf 0) [] = outTree (rename I st.polys arg .term []) :=
            rename_tree hI hc.rel.px.polys arg ha .term (by decide) []
          have hres : GebBoot.«Modules.rename» (GebBoot.«Modules.stVis» s)
              (GebBoot.«Modules.stPolys» s) (sexpTree res) (leaf 1) [] =
                outTree (rename st.vis st.polys res .type []) :=
            rename_tree hc.rel.vis hc.rel.px.polys res hr .type (by decide) []
          rw [show RoseTree.node none [p0, RoseTree.node none [atom xn, RoseTree.node none as,
            res]] = slist [p0, slist [atom xn, slist as, res]] from rfl]
          unfold GebBoot.«Modules.bindParam»
          rw [hok]
          simp only [List.length_cons, List.length_nil, eq_ofBool, isList_sexpTree,
            isAtom_sexpTree, ite_ofBool, label_slist, label_atom, Option.isNone_none,
            Option.isSome_none, Option.isSome_some, label_leaf, ne_eq, Nat.one_ne_zero,
            not_false_eq_true, ↓reduceIte, Nat.zero_add, Nat.reduceAdd, Nat.reduceBEq,
            Bool.false_eq_true, arity_slist, nameOf_atom, qualify_eq, children_slist,
            paramVars_eq, harg, hres, single_eq,
            show Const.child (sexpTree (slist [p0, slist [atom xn, slist as, res]])) (leaf 1) =
              sexpTree (slist [atom xn, slist as, res]) from rfl,
            show Const.child (sexpTree (slist [atom xn, slist as, res])) (leaf 0) =
              sexpTree (atom xn) from rfl,
            show Const.child (sexpTree (slist [atom xn, slist as, res])) (leaf 1) =
              sexpTree (slist as) from rfl,
            show Const.child (sexpTree (slist [atom xn, slist as, res])) (leaf 2) =
              sexpTree res from rfl]
          simp only [show ∀ i, '%' :: 'm' :: Csexp.decOf i = paramVar i from fun _ ↦ rfl]
          have hlen : (as.zipIdx.map fun x ↦ paramVar x.2).length = as.length := by
            rw [List.length_map, List.length_zipIdx]
          generalize as.zipIdx.map (fun x ↦ paramVar x.2) = vs at hlen ⊢
          rw [atomOf_eq]
          congr 1
          rcases vs with _ | ⟨v, vs⟩
          · simp only [List.map_nil, nonEmpty_eq, List.isEmpty_nil, label_ofBool, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, not_true_eq_false, outTree_none, List.map_cons,
              outTree_atom]
            rfl
          · rw [zipWith2_eq _ _ _
    (Nat.le_of_eq (by rw [List.length_map, List.length_map, hlen])),
              zipBind_eq (pl := GebBoot.«Modules.stPolys» s) hc.rel.vis hc.rel.px.polys as
                (fun A hA ↦ ((plain_node _ _).mp hP).2 A hA)]
            simp only [List.map_cons, nonEmpty_eq, List.isEmpty_cons, label_ofBool, Bool.not_false,
              Bool.false_eq_true, ↓reduceIte, Nat.one_ne_zero, not_false_eq_true,
              outTree_none, outTree_atom, List.map_map]
            rfl
        · have hAs : ∀ A ∈ as, Plain A := fun A hA ↦ ((plain_node _ _).mp hP).2 A hA
          repeat' first
            | exact usesIn_atom _ _
            | exact usesIn_rename' hc _ _ ha _ _
            | exact usesIn_rename' hc _ _ hr _ _
            | refine usesIn_ite ?_ ?_
            | refine usesIn_slist ?_
            | refine all_cons ?_ ?_
            | exact fun _ h ↦ absurd h List.not_mem_nil
            | refine List.forall_mem_map.mpr fun x hx ↦ ?_
            | exact usesIn_rename' hc _ _ (hAs _ (List.of_mem_zip hx).1) _ _
      · rw [show RoseTree.node none (h :: P :: res :: w :: ds) = slist (h :: P :: res :: w :: ds)
          from rfl, bindParam_other grec _ imp hok' p0 _ rfl rfl]
        simp only [slist, RoseTree.children_node, RoseTree.label_node]
        exact hfail _
    · rw [hsig.1 x rfl, ← atom, bindParam_atom grec _ imp hok p0 x, qualify_eq,
        show GebBoot.«Modules.rename» imp (GebBoot.«Modules.stPolys» s) (sexpTree arg) (leaf 1) [] =
          outTree (rename I st.polys arg .type []) from
          rename_tree hI hc.rel.px.polys arg ha .type (by decide) [],
        show GebBoot.«Modules.mkList» [GebBoot.«Modules.aDeftypeM»,
            GebBoot.«Modules.atomOf» (nameTree (qualify inst x)),
            outTree (rename I st.polys arg .type [])] =
          outTree (slist [atom "deftype".toList, atom (qualify inst x),
            rename I st.polys arg .type []]) from
          by rw [← declForm_eq _ (plain_atom _) _ [_]]; rfl]
      exact declEmit_mirrors hc x (qualify inst x) _
        (usesIn_declForm _ (plain_atom _) _ (all_cons (usesIn_rename' hc I arg ha .type [])
          fun _ h ↦ absurd h List.not_mem_nil)) []
  · have hl : (p0 :: sig :: c3 :: cs).length ≠ 2 := by
      rw [List.length_cons, List.length_cons, List.length_cons]
      omega
    rw [bindParam_len grec _ imp hok' _ hl, show RoseTree.children (slist (p0 :: sig :: c3 :: cs)) =
      p0 :: sig :: c3 :: cs from RoseTree.children_node _ _]
    exact hfail _

theorem bindParam_fail (grec : Tree → ModSt → Tree → ModSt) (inst imp : Tree) (s : ModSt)
    (p arg : Tree) (h : s.1 = leaf 0) :
    (GebBoot.«Modules.bindParam» grec inst imp s p arg).1 = leaf 0 := by
  unfold GebBoot.«Modules.bindParam»
  rw [h]
  rfl

/-- The binding of a template's parameters to an import's arguments written in Geb mirrors
Lean's, where the parameters are lists, the arguments are as the reader writes them and are at
least as many, and the invariants of emission hold of every state that keeps the names declared
with type parameters and their declarations. -/
theorem bindFold_mirrors {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {grec : Tree → ModSt → Tree → ModSt} {lrec : ElabK}
    {st₀ : ElabState} (hctx : ∀ s st, UseRel RR MR st₀ s st → EmitCtx RR MR grec lrec s st)
    {imp : Tree} {I : Visible} (hI : VisRel imp I) (inst : Ident) (params : List SExp)
    (hps : ∀ p ∈ params, Plain p ∧ p.label = none) (args : List SExp)
    (hargs : ∀ a ∈ args, Plain a) (hl : params.length ≤ args.length) {s : ModSt}
    {st : ElabState} (h : UseRel RR MR st₀ s st) :
    Mirrors (UseRel RR MR st₀)
      (Const.foldr (fun p (k : Tree → ModSt → ModSt) i acc ↦ k (Const.add i (leaf 1))
          (GebBoot.«Modules.bindParam» grec (nameTree inst) imp acc p
            (GebBoot.«Prelude.at» (args.map sexpTree) i)))
        (fun _ acc ↦ acc) (params.map sexpTree) (leaf 0) s)
      ((params.zip args).foldlM (fun acc (prm, arg) ↦ bindParam lrec inst I acc prm arg) st) := by
  rw [foldr_zip (fun acc p a ↦ GebBoot.«Modules.bindParam» grec (nameTree inst) imp acc p a)
      (args.map sexpTree) (params.map sexpTree) 0 s
      (by rw [List.length_map, List.length_map, Nat.add_zero]; exact hl),
    List.drop_zero, List.zip_map]
  refine mirrors_foldl_fail (UseRel RR MR st₀) (Prod.map sexpTree sexpTree)
    (fun acc q ↦ GebBoot.«Modules.bindParam» grec (nameTree inst) imp acc q.1 q.2)
    (fun acc q ↦ bindParam lrec inst I acc q.1 q.2) (params.zip args) (fun _ _ h ↦ h.1.ok)
    (fun q hq s' st' h' ↦ ?_) (fun s' b hs ↦ bindParam_fail grec _ imp s' b.1 b.2 hs) s st h
  obtain ⟨hp, ha⟩ := List.of_mem_zip hq
  obtain ⟨hpp, hpl⟩ := hps q.1 hp
  obtain ⟨a, cs, hq1⟩ : ∃ a cs, q.1 = RoseTree.node a cs :=
    ⟨_, _, (RoseTree.node_label_children q.1).symm⟩
  rw [hq1, RoseTree.label_node] at hpl
  rw [hq1, hpl] at hpp
  rw [Prod.map_fst, Prod.map_snd, hq1, hpl]
  rw [← useRel_congr h'.2.1 h'.2.2]
  exact bindParam_mirrors (hctx s' st' h') hI inst cs ((plain_node _ _).mp hpp).2 q.2 (hargs q.2 ha)

/-! ## Instances of templates -/

/-- The forms of a block elaborated written in Geb from a failed state leave it failed, where
the elaboration of each form does. -/
theorem foldl_fail (grec : Tree → ModSt → Tree → ModSt) (pre : Tree)
    (hfail : ∀ s e, s.1 = leaf 0 → (grec pre s e).1 = leaf 0) :
    ∀ (es : List Tree) (s : ModSt), s.1 = leaf 0 →
      (es.foldl (fun s e ↦ grec pre s e) s).1 = leaf 0 :=
  fun es ↦ List.rec (fun _ h ↦ h) (fun e es ih s h ↦ by
    rw [List.foldl_cons]
    exact ih _ (hfail s e h)) es

/-- A template's instance written in Geb mirrors {name}`Geb.Kernel.instantiate`, where the
template's record holds its parameters, exports, forms and scope, the parameters are lists, the
arguments are as the reader writes them and are at least as many, the invariants of emission
hold of every state that keeps the importer's names declared with type parameters and their
declarations, and the elaborations of the template's forms mirror each other and keep a property
of Lean's states that depends on those names and declarations alone. -/
theorem instantiate_mirrors {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {grec : Tree → ModSt → Tree → ModSt} {lrec : ElabK}
    {Q : ElabState → Prop}
    (hQ : ∀ st st', st'.polys = st.polys → st'.decls = st.decls → Q st → Q st')
    {s : ModSt} {st : ElabState} (h : StRel RR MR s st) (hq : Q st)
    (hctx : ∀ s' st', UseRel RR MR st s' st' → EmitCtx RR MR grec lrec s' st')
    (d : Tree) (params : List SExp) (exports : List Ident) (forms : List SExp) (scope : Visible)
    (hd0 : Const.children (Const.child d (leaf 0)) = params.map sexpTree)
    (hd1 : Const.children (Const.child d (leaf 1)) = exports.map nameTree)
    (hd2 : Const.children (Const.child d (leaf 2)) = forms.map sexpTree)
    (hd3 : VisRel (Const.child d (leaf 3)) scope)
    (hps : ∀ p ∈ params, Plain p ∧ p.label = none) (inst : Ident) (args : List SExp)
    (hargs : ∀ a ∈ args, Plain a) (hl : params.length ≤ args.length)
    (hrec : ∀ f ∈ forms, ∀ s' st', StRel RR MR s' st' → Q st' →
      Mirrors (fun s a ↦ StRel RR MR s a ∧ Q a) (grec (nameTree inst) s' (sexpTree f))
        (lrec inst st' f))
    (hfail : ∀ s' e, s'.1 = leaf 0 → (grec (nameTree inst) s' e).1 = leaf 0) :
    Mirrors (fun s a ↦ StRel RR MR s a ∧ Q a)
      (GebBoot.«Modules.instantiate» grec s d (nameTree inst) (args.map sexpTree))
      (instantiate lrec st params exports forms scope inst args) := by
  unfold GebBoot.«Modules.instantiate» instantiate
  rw [hd0, hd1, hd2, elabForms_eq]
  have h0 : UseRel RR MR st (GebBoot.«Modules.mkSt» (Const.child d (leaf 3))
      (GebBoot.«Modules.stOut» s) (GebBoot.«Modules.stReg» s) (exports.map nameTree) []
      (GebBoot.«Modules.stMods» s) (GebBoot.«Modules.stPx» s))
      { st with vis := scope, exports := exports, members := [] } :=
    ⟨⟨rfl, hd3, h.out, h.reg, rfl, rfl, h.mods, pxRel_withState h.px rfl rfl rfl rfl rfl rfl⟩, rfl,
      rfl⟩
  refine mirrors_bind (fun s1 ↦ (forms.map sexpTree).foldl (fun s e ↦ grec (nameTree inst) s e) s1)
    (bindFold_mirrors hctx h.vis inst params hps args hargs hl h0) (fun s1 st1 _ _ h1 ↦ ?_)
    (fun s1 hs1 ↦ foldl_fail grec _ hfail _ s1 hs1)
  exact mirrors_foldl_fail (fun s a ↦ StRel RR MR s a ∧ Q a) sexpTree
    (fun s e ↦ grec (nameTree inst) s e) (fun st f ↦ lrec inst st f) forms (fun _ _ h ↦ h.1.ok)
    (fun f hf s' st' h' ↦ hrec f hf s' st' h'.1 h'.2) hfail s1 st1
    ⟨h1.1, hQ st st1 h1.2.1 h1.2.2 hq⟩

/-! ## Certificates -/

theorem child_sexpTree_slist (cs : List SExp) (i : ℕ) :
    Const.child (sexpTree (slist cs)) (leaf i) = (cs.map sexpTree).getD i (leaf 0) := by
  rw [sexpTree_slist, child_eq, RoseTree.children_node, label_leaf]

/-- The certificates an import supplies written in Geb are {name}`Geb.Kernel.certificates`',
where the parameters are lists, the arguments are as the reader writes them and at least as many,
and the argument of each certificate parameter is a name. -/
theorem certificates_eq {vis : Tree} {V : Visible} (hV : VisRel vis V) (params args : List SExp)
    (hps : ∀ p ∈ params, Plain p ∧ p.label = none) (hargs : ∀ a ∈ args, Plain a)
    (hl : params.length ≤ args.length)
    (hc : ∀ q ∈ params.zip args, ∀ sig ∈ q.1.children[1]?, sig.label = none →
      sig.children.length = 2 → q.2.label.isSome) :
    GebBoot.«Modules.certificates» vis (params.map sexpTree) (args.map sexpTree) =
      (certificates V params args).map sexpTree := by
  unfold GebBoot.«Modules.certificates» certificates
  rw [zipWith2_eq _ _ _ (by rw [List.length_map, List.length_map]; exact hl), List.zipWith_map,
    ← List.map_uncurry_zip_eq_zipWith, Const.foldr]
  have hz : ∀ q ∈ params.zip args, Plain q.1 ∧ q.1.label = none ∧ Plain q.2 := fun q hq ↦
    ⟨(hps _ (List.of_mem_zip hq).1).1, (hps _ (List.of_mem_zip hq).1).2,
      hargs _ (List.of_mem_zip hq).2⟩
  revert hz hc
  generalize params.zip args = ps
  refine List.rec (fun _ _ ↦ rfl) (fun q ps ih hc hz ↦ ?_) ps
  rw [List.map_cons, List.foldr_cons, ih (fun q' hq' ↦ hc q' (List.mem_cons_of_mem _ hq'))
    (fun q' hq' ↦ hz q' (List.mem_cons_of_mem _ hq')), List.filterMap_cons, append_eq]
  obtain ⟨p, a⟩ := q
  obtain ⟨hp, hpl, ha⟩ := hz (p, a) List.mem_cons_self
  have hca := hc (p, a) List.mem_cons_self
  obtain ⟨b, cs, rfl⟩ : ∃ b cs, p = RoseTree.node b cs :=
    ⟨_, _, (RoseTree.node_label_children p).symm⟩
  rw [RoseTree.label_node] at hpl
  subst hpl
  rw [plain_node] at hp
  dsimp only [Function.uncurry] at hca ⊢
  rw [show RoseTree.node none cs = slist cs from rfl, child_sexpTree_slist]
  simp only [slist, RoseTree.children_node] at hca ⊢
  rcases cs with _ | ⟨c0, _ | ⟨sig, cs⟩⟩
  · rfl
  · rfl
  obtain ⟨b, ds, rfl⟩ : ∃ b ds, sig = RoseTree.node b ds :=
    ⟨_, _, (RoseTree.node_label_children sig).symm⟩
  simp only [List.map_cons, List.getD_cons_succ, List.getD_cons_zero, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.mem_def] at hca ⊢
  rcases b with _ | x
  swap
  · rfl
  rw [show RoseTree.node none ds = slist ds from rfl, isList_sexpTree, arity_slist, label_slist,
    child_sexpTree_slist, child_sexpTree_slist]
  simp only [slist, RoseTree.children_node, RoseTree.label_node, Option.bind_eq_bind,
    Option.bind_some] at hca ⊢
  rcases ds with _ | ⟨h, _ | ⟨P, _ | ⟨r, ds⟩⟩⟩
  · rfl
  · rfl
  swap
  · rw [List.length_cons, List.length_cons, List.length_cons, eq_ofBool,
      show (ds.length + 1 + 1 + 1 == 2) = false from rfl]
    rfl
  obtain ⟨c, rfl⟩ : ∃ c, a = atom c := by
    have hs := hca _ rfl (RoseTree.label_node _ _) (by rw [RoseTree.children_node]; rfl)
    obtain ⟨ba, bs, rfl⟩ : ∃ b cs, a = RoseTree.node b cs :=
      ⟨_, _, (RoseTree.node_label_children a).symm⟩
    rw [RoseTree.label_node] at hs
    rcases ba with _ | c
    · cases hs
    · exact ⟨c, by rw [((plain_node _ _).mp ha).1 c rfl]; rfl⟩
  rw [nameOf_atom, certName_eq hV, atomOf_eq, outTree_atom]
  rfl

/-! ## Instances at opaque arguments -/

/-- A trie of visible names with a list of names put in it holds the list before the names it
held, the first entry of a name the one that holds. -/
theorem visRel_putAll {t : Tree} {V : Visible} (hV : VisRel t V) (σ : Visible) :
    VisRel (GebBoot.«Trie.putAll» (σ.map pairTree) t) (σ ++ V) := by
  intro x
  unfold GebBoot.«Trie.putAll»
  rw [Const.foldr]
  refine List.rec (hV x) (fun ⟨k, v⟩ σ ih ↦ ?_) σ
  rw [List.map_cons, List.foldr_cons, pairTree, child_node2_zero, child_node2_one, find_put, ih,
    List.cons_append, lookup_cons_ite]
  by_cases h : x = k
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (congrArg nameTree h)),
      ite_eq_left_of_eq_true _ _ (eq_true h)]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun e ↦ h (nameTree_injective e)),
      ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- The fold by which {lit}`genericArgs` numbers the elements of a list, from the last. -/
theorem foldr_countBy (g : Tree → Tree → Tree) :
    ∀ (xs : List Tree) (n : ℕ), xs.length ≤ n →
      Const.foldr (fun x (acc : Tree × List Tree) ↦ (Const.sub acc.1 (leaf 1),
        g x (Const.sub acc.1 (leaf 1)) :: acc.2)) (leaf n, []) xs =
        (leaf (n - xs.length),
          (xs.zip (List.range' (n - xs.length) xs.length)).map fun q ↦ g q.1 (leaf q.2)) := by
  intro xs
  refine List.rec (fun n _ ↦ ?_) (fun x xs ih n hx ↦ ?_) xs
  · rw [Const.foldr, List.foldr_nil, List.length_nil, Nat.sub_zero]
    rfl
  · rw [List.length_cons] at hx
    rw [Const.foldr, List.foldr_cons, ← Const.foldr, ih n (by omega), List.length_cons]
    dsimp only
    rw [FreeTopos.Agreement.Base.sub_leaf, List.range'_succ, List.zip_cons_cons, List.map_cons,
      Nat.sub_sub, show n - (xs.length + 1) + 1 = n - xs.length by omega]

/-- The fresh argument of a template's parameter at a position, at which the instance at opaque
arguments ({name}`Geb.Kernel.genericOf`) binds it: a sort's, or another's. -/
def genericArg (p : SExp) (i : ℕ) : SExp :=
  atom ('%' :: (if (p.children[1]?.bind (·.label)).isSome then 's' else 'p') :: Csexp.decOf i)

theorem isAtom_getD_one (cs : List SExp) :
    GebBoot.«Reader.isAtom» ((cs.map sexpTree).getD 1 (leaf 0)) =
      ofBool (cs[1]?.bind (·.label)).isSome := by
  rcases cs with _ | ⟨a, _ | ⟨b, cs⟩⟩
  · rfl
  · rfl
  · rw [List.map_cons, List.map_cons, List.getD_cons_succ, List.getD_cons_zero, isAtom_sexpTree]
    rfl

/-- The fresh arguments of a template's parameters written in Geb are
{name}`Geb.Kernel.genericOf`'s, where the parameters are lists. -/
theorem genericArgs_eq (ps : List SExp) (hps : ∀ p ∈ ps, p.label = none) :
    GebBoot.«Modules.genericArgs» (ps.map sexpTree) =
      (ps.zipIdx.map fun q ↦ genericArg q.1 q.2).map sexpTree := by
  unfold GebBoot.«Modules.genericArgs»
  rw [SerializeMirror.length_eq, foldr_countBy _ _ _ le_rfl, Nat.sub_self, List.length_map,
    List.zipIdx_eq_zip_range', List.map_map, List.zip_map_left, List.map_map]
  refine List.map_congr_left fun q hq ↦ ?_
  obtain ⟨b, cs, hp⟩ : ∃ b cs, q.1 = RoseTree.node b cs :=
    ⟨_, _, (RoseTree.node_label_children q.1).symm⟩
  have hb := hps q.1 (List.of_mem_zip hq).1
  rw [hp, RoseTree.label_node] at hb
  subst hb
  dsimp only [Function.comp, genericArg, Prod.map_fst, Prod.map_snd, id]
  simp only [hp]
  rw [show RoseTree.node none cs = slist cs from rfl, child_sexpTree_slist, isAtom_getD_one,
    ite_ofBool, sexpTree_atom]
  change Const.node (leaf 1) (leaf 37 :: _ :: GebBoot.«Typing.decimalChars» (leaf q.2)) = _
  rw [decimalChars_eq, show (slist cs).children = cs from RoseTree.children_node _ _]
  cases (cs[1]?.bind (·.label)).isSome <;> rfl

theorem zip_zipIdx_map {α β : Type} (g : α × ℕ → β) (l : List α) :
    l.zip (l.zipIdx.map g) = l.zipIdx.map fun x ↦ (x.1, g x) := by
  rw [List.zipIdx_eq_zip_range']
  generalize 0 = n
  revert n
  refine List.rec (fun _ ↦ rfl) (fun a l ih n ↦ ?_) l
  rw [List.length_cons, List.range'_succ, List.zip_cons_cons, List.map_cons, List.zip_cons_cons,
    ih, List.map_cons]

/-- The sorts among a template's parameters with their fresh arguments written in Geb are
{name}`Geb.Kernel.genericOf`'s, where the parameters are lists. -/
theorem genericSorts_eq (ps : List SExp) (hps : ∀ p ∈ ps, p.label = none) :
    Const.foldr (fun x acc ↦
        if (GebBoot.«Reader.isAtom» (Const.child (Const.child x (leaf 0)) (leaf 1))).label ≠ 0 then
          GebBoot.«Reader.node2» (leaf 0)
            (GebBoot.«Reader.nameOf» (Const.child (Const.child x (leaf 0)) (leaf 1)))
            (GebBoot.«Reader.nameOf» (Const.child x (leaf 1))) :: acc
        else acc) []
      (GebBoot.«Modules.zipWith2» (fun p a ↦ GebBoot.«Reader.node2» (leaf 0) p a)
        (ps.map sexpTree) (GebBoot.«Modules.genericArgs» (ps.map sexpTree))) =
      ((ps.zip (ps.zipIdx.map fun q ↦ genericArg q.1 q.2)).filterMap fun q ↦ do
        pure ((← (← q.1.children[1]?).label), ← q.2.label)).map pairTree := by
  rw [genericArgs_eq ps hps, zipWith2_eq _ _ _ (by simp only [List.length_map,
    List.length_zipIdx, le_refl]), List.zipWith_map, ← List.map_uncurry_zip_eq_zipWith, Const.foldr]
  have hz : ∀ q ∈ ps.zip (ps.zipIdx.map fun q ↦ genericArg q.1 q.2),
      q.1.label = none ∧ ∃ i, q.2 = genericArg q.1 i := by
    intro q hq
    rw [zip_zipIdx_map, List.mem_map] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    exact ⟨hps x.1 (List.fst_mem_of_mem_zipIdx hx), x.2, rfl⟩
  revert hz
  generalize ps.zip (ps.zipIdx.map fun q ↦ genericArg q.1 q.2) = qs
  refine List.rec (fun _ ↦ rfl) (fun q qs ih hz ↦ ?_) qs
  rw [List.map_cons, List.foldr_cons, ih (fun q' hq' ↦ hz q' (List.mem_cons_of_mem _ hq')),
    List.filterMap_cons]
  obtain ⟨hl, i, hi⟩ := hz q List.mem_cons_self
  obtain ⟨p, a⟩ := q
  dsimp only at hl hi
  subst hi
  obtain ⟨cs, rfl⟩ : ∃ cs, p = slist cs :=
    ⟨p.children, (RoseTree.node_label_children p).symm.trans (by rw [hl]; rfl)⟩
  dsimp only [Function.uncurry]
  simp only [child_node2_zero, child_node2_one, child_sexpTree_slist, isAtom_getD_one, ite_ofBool]
  simp only [slist, RoseTree.children_node]
  rcases cs with _ | ⟨c0, _ | ⟨sig, cs⟩⟩
  · rfl
  · rfl
  obtain ⟨b, ds, rfl⟩ : ∃ b ds, sig = RoseTree.node b ds :=
    ⟨_, _, (RoseTree.node_label_children sig).symm⟩
  rcases b with _ | x
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some,
      RoseTree.label_node]
    rfl
  · simp only [List.map_cons, List.getD_cons_succ, List.getD_cons_zero, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.bind_some, RoseTree.label_node, nameOf_node, genericArg,
      nameOf_atom]
    rfl

/-- A template's parameter that {name}`Geb.Kernel.bindParam` reads as a sort, a certificate or
an operation whose argument types are a list. -/
def wellParam (p : SExp) : Bool :=
  match p.children with
  | [_, sig] =>
    match sig.label, sig.children with
    | some _, _ => true
    | none, [_, _] => true
    | none, [_, args, _] => args.label.isNone
    | none, _ => false
  | _ => false

/-- The declaration of a parameter's fresh argument in a template's instance at opaque arguments,
as {name}`Geb.Kernel.genericOf` writes it, in a scope and over names declared with type
parameters. -/
def genericDecl (V : Visible) (P : Polys) (q : SExp × SExp) : Option SExp :=
  match q.1.children[1]? with
  | some sig =>
    match sig.label, sig.children with
    | some _, _ => some (slist [atom ['%', 's', 'o', 'r', 't'], q.2])
    | none, [_, xs, res] => some (slist [atom ['%', 'p', 'o', 's', 't', 'u', 'l', 'a', 't', 'e'],
        q.2, xs.children.foldr (fun A r ↦ slist [atom ['A', 'r', 'r', 'o', 'w'],
          rename V P A .type [], r]) (rename V P res .type [])])
    | none, [_, _] => none
    | none, _ => some (slist [atom ['%', 'p', 'o', 's', 't', 'u', 'l', 'a', 't', 'e'], q.2])
  | none => some (slist [atom ['%', 'p', 'o', 's', 't', 'u', 'l', 'a', 't', 'e'], q.2])

/-- The type of an operation parameter's fresh argument written in Geb is
{name}`Geb.Kernel.genericOf`'s. -/
theorem arrows_eq {vis pl : Tree} {V : Visible} {P : Polys} (hV : VisRel vis V)
    (hP : PolyRel pl P) (R : SExp) (as : List SExp) (has : ∀ A ∈ as, Plain A) :
    Const.foldr (fun A r ↦ GebBoot.«Modules.mkList» (GebBoot.«Modules.aArrowM» ::
        GebBoot.«Modules.rename» vis pl A (leaf 1) [] :: GebBoot.«Prelude.single» r))
      (outTree R) (as.map sexpTree) =
      outTree (as.foldr (fun A r ↦ slist [atom ['A', 'r', 'r', 'o', 'w'], rename V P A .type [], r])
        R) := by
  rw [Const.foldr]
  revert has
  refine List.rec (fun _ ↦ rfl) (fun A as ih has ↦ ?_) as
  rw [List.map_cons, List.foldr_cons, ih (fun B hB ↦ has B (List.mem_cons_of_mem _ hB)),
    List.foldr_cons, show GebBoot.«Modules.rename» vis pl (sexpTree A) (leaf 1) [] =
      outTree (rename V P A .type []) from
      rename_tree hV hP A (has A List.mem_cons_self) .type (by decide) [],
    ← mkList_eq, List.map_cons, outTree_atom, sexpTree_atom]
  rfl

/-- The declarations of the fresh arguments of a template's parameters written in Geb are
{name}`Geb.Kernel.genericOf`'s, where the parameters are lists as the reader writes them that
{name}`Geb.Kernel.bindParam` reads. -/
theorem genericDecls_eq {vis pl : Tree} {V : Visible} {P : Polys} (hV : VisRel vis V)
    (hP : PolyRel pl P) (ps : List SExp)
    (hps : ∀ p ∈ ps, Plain p ∧ p.label = none ∧ wellParam p = true) :
    Const.foldr (fun x10 x11 ↦
        have x12 := Const.child x10 (leaf 1)
        have x13 := Const.child (Const.child x10 (leaf 0)) (leaf 1)
        if (GebBoot.«Reader.isAtom» x13).label ≠ 0 then
          GebBoot.«Modules.mkList» (GebBoot.«Modules.aSort» :: GebBoot.«Prelude.single» x12) :: x11
        else if (if (GebBoot.«Reader.isList» x13).label ≠ 0 then
            Const.eq (Const.arity x13) (leaf 2) else leaf 0).label ≠ 0 then x11
        else GebBoot.«Modules.mkList» (GebBoot.«Modules.aPostulate» :: x12 ::
          GebBoot.«Prelude.single» (Const.foldr (fun x14 x15 ↦ GebBoot.«Modules.mkList»
            (GebBoot.«Modules.aArrowM» :: GebBoot.«Modules.rename» vis pl x14 (leaf 1) [] ::
              GebBoot.«Prelude.single» x15))
            (GebBoot.«Modules.rename» vis pl (Const.child x13 (leaf 2)) (leaf 1) [])
            (Const.children (Const.child x13 (leaf 1))))) :: x11) []
      (GebBoot.«Modules.zipWith2» (fun x10 x11 ↦ GebBoot.«Reader.node2» (leaf 0) x10 x11)
        (ps.map sexpTree) (GebBoot.«Modules.genericArgs» (ps.map sexpTree))) =
      ((ps.zip (ps.zipIdx.map fun q ↦ genericArg q.1 q.2)).filterMap (genericDecl V P)).map
        outTree := by
  rw [genericArgs_eq ps fun p hp ↦ (hps p hp).2.1, zipWith2_eq _ _ _ (by simp only
    [List.length_map, List.length_zipIdx, le_refl]), List.zipWith_map,
    ← List.map_uncurry_zip_eq_zipWith, Const.foldr]
  have hz : ∀ q ∈ ps.zip (ps.zipIdx.map fun q ↦ genericArg q.1 q.2),
      (Plain q.1 ∧ q.1.label = none ∧ wellParam q.1 = true) ∧ ∃ i, q.2 = genericArg q.1 i := by
    intro q hq
    rw [zip_zipIdx_map, List.mem_map] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    exact ⟨hps x.1 (List.fst_mem_of_mem_zipIdx hx), x.2, rfl⟩
  revert hz
  generalize ps.zip (ps.zipIdx.map fun q ↦ genericArg q.1 q.2) = qs
  refine List.rec (fun _ ↦ rfl) (fun q qs ih hz ↦ ?_) qs
  rw [List.map_cons, List.foldr_cons, ih (fun q' hq' ↦ hz q' (List.mem_cons_of_mem _ hq')),
    List.filterMap_cons]
  obtain ⟨⟨hpp, hl, hw⟩, i, hi⟩ := hz q List.mem_cons_self
  obtain ⟨p, a⟩ := q
  dsimp only at hpp hl hw hi
  subst hi
  obtain ⟨cs, rfl⟩ : ∃ cs, p = slist cs :=
    ⟨p.children, (RoseTree.node_label_children p).symm.trans (by rw [hl]; rfl)⟩
  dsimp only [Function.uncurry]
  simp only [child_node2_zero, child_node2_one, child_sexpTree_slist]
  rcases cs with _ | ⟨k, _ | ⟨sig, _ | ⟨c3, cs⟩⟩⟩
  · simp only [wellParam, slist, RoseTree.children_node, Bool.false_eq_true] at hw
  · simp only [wellParam, slist, RoseTree.children_node, Bool.false_eq_true] at hw
  swap
  · simp only [wellParam, slist, RoseTree.children_node, Bool.false_eq_true] at hw
  obtain ⟨b, ds, rfl⟩ : ∃ b ds, sig = RoseTree.node b ds :=
    ⟨_, _, (RoseTree.node_label_children sig).symm⟩
  have hsig := ((plain_node _ _).mp hpp).2 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [plain_node] at hsig
  simp only [List.map_cons, List.getD_cons_succ, List.getD_cons_zero, genericDecl, slist,
    RoseTree.children_node, List.getElem?_cons_succ, List.getElem?_cons_zero, RoseTree.label_node]
  rcases b with _ | x
  swap
  · rw [hsig.1 x rfl, ← atom, isAtom_sexpTree, label_atom, ite_ofBool, Option.isSome_some,
      ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    change _ = (slist [atom ['%', 's', 'o', 'r', 't'], genericArg _ i] :: _).map outTree
    rw [List.map_cons, ← mkList_eq, List.map_cons, List.map_cons, List.map_nil, genericArg,
      outTree_atom, outTree_atom]
    rfl
  have hds := hsig.2
  rw [show RoseTree.node none ds = slist ds from rfl, isAtom_sexpTree, label_slist, ite_ofBool,
    Option.isSome_none, isList_sexpTree, label_slist, Option.isNone_none, ite_ofBool,
    arity_slist, eq_ofBool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases ds with _ | ⟨h, _ | ⟨xs, _ | ⟨res, _ | ⟨c4, ds⟩⟩⟩⟩
  · simp only [wellParam, slist, RoseTree.children_node, RoseTree.label_node,
      Bool.false_eq_true] at hw
  · simp only [wellParam, slist, RoseTree.children_node, RoseTree.label_node,
      Bool.false_eq_true] at hw
  · rfl
  swap
  · simp only [wellParam, slist, RoseTree.children_node, RoseTree.label_node,
      Bool.false_eq_true] at hw
  simp only [wellParam, slist, RoseTree.children_node, RoseTree.label_node,
    Option.isNone_iff_eq_none] at hw
  obtain ⟨as, rfl⟩ : ∃ as, xs = slist as :=
    ⟨xs.children, (RoseTree.node_label_children xs).symm.trans (by rw [hw]; rfl)⟩
  have has := (plain_node _ _).mp (hds _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hres := hds res (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [child_sexpTree_slist, child_sexpTree_slist, List.map_cons, List.map_cons, List.map_cons,
    List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_zero, List.getD_cons_succ,
    List.getD_cons_zero, children_slist, List.length_cons, List.length_cons, List.length_cons,
    List.length_nil]
  simp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceBEq, label_ofBool, Bool.false_eq_true,
    ↓reduceIte, ne_eq]
  rw [show GebBoot.«Modules.rename» vis pl (sexpTree res) (leaf 1) [] =
      outTree (rename V P res .type []) from rename_tree hV hP res hres .type (by decide) [],
    arrows_eq hV hP _ as has.2]
  change _ = (slist [atom ['%', 'p', 'o', 's', 't', 'u', 'l', 'a', 't', 'e'], genericArg _ i, _] ::
    _).map outTree
  rw [List.map_cons, ← mkList_eq, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    genericArg, outTree_atom, outTree_atom, show (slist as).children = as from
      RoseTree.children_node _ _]
  rfl

theorem plain_child {c : SExp} (hc : Plain c) {x : SExp} (hx : x ∈ c.children) : Plain x := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, c = RoseTree.node a cs :=
    ⟨_, _, (RoseTree.node_label_children c).symm⟩
  rw [RoseTree.children_node] at hx
  exact ((plain_node _ _).mp hc).2 x hx

/-- The uses in the declaration of a parameter's fresh argument are those its renamed types
have. -/
theorem genericDecl_usesIn {S : Ident → Prop} {V : Visible} {P : Polys}
    (hR : ∀ c, Plain c → UsesIn S (rename V P c .type [])) (q : SExp × SExp) (hq : Plain q.1)
    (hq2 : UsesIn S q.2) (d : SExp) (hd : genericDecl V P q = some d) : UsesIn S d := by
  have hnil : ∀ c ∈ ([] : List SExp), UsesIn S c := fun _ h ↦ absurd h List.not_mem_nil
  unfold genericDecl at hd
  split at hd
  · rename_i sig hsig
    have hps := plain_child hq (List.mem_of_getElem? hsig)
    split at hd
    · cases hd
      exact usesIn_slist (all_cons (usesIn_atom S _) (all_cons hq2 hnil))
    · rename_i xs res _ hc
      cases hd
      refine usesIn_slist (all_cons (usesIn_atom S _) (all_cons hq2 (all_cons ?_ hnil)))
      have hxs := plain_child hps (by rw [hc]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      have hres := plain_child hps
        (by rw [hc]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have has : ∀ A ∈ xs.children, Plain A := fun A hA ↦ plain_child hxs hA
      revert has
      refine List.rec (fun _ ↦ hR res hres) (fun A as ih has ↦ ?_) xs.children
      rw [List.foldr_cons]
      exact usesIn_slist (all_cons (usesIn_atom S _) (all_cons (hR A (has A List.mem_cons_self))
        (all_cons (ih fun B hB ↦ has B (List.mem_cons_of_mem _ hB)) hnil)))
    · cases hd
    · cases hd
      exact usesIn_slist (all_cons (usesIn_atom S _) (all_cons hq2 hnil))
  · cases hd
    exact usesIn_slist (all_cons (usesIn_atom S _) (all_cons hq2 hnil))

/-- The emission of declarations written in Geb mirrors Lean's, where the declarations' uses
name declarations. -/
theorem emitFold_mirrors {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {grec : Tree → ModSt → Tree → ModSt} {lrec : ElabK}
    {st₀ : ElabState} (hctx : ∀ s st, UseRel RR MR st₀ s st → EmitCtx RR MR grec lrec s st)
    (ds : List SExp) (hU : ∀ d ∈ ds, UsesIn (Declared st₀) d) {s : ModSt} {st : ElabState}
    (h : UseRel RR MR st₀ s st) :
    Mirrors (UseRel RR MR st₀)
      ((ds.map outTree).foldl (fun acc f ↦ GebBoot.«Modules.emitForm» grec acc f []) s)
      (ds.foldlM (fun acc d ↦ emitForm lrec acc d) st) := by
  refine mirrors_foldl_fail (UseRel RR MR st₀) outTree
    (fun acc f ↦ GebBoot.«Modules.emitForm» grec acc f []) (fun acc d ↦ emitForm lrec acc d) ds
    (fun _ _ h ↦ h.1.ok) (fun d hd s' st' h' ↦ ?_)
    (fun s' b hs ↦ by rw [emitForm_fail _ _ hs]; exact hs) s st h
  have hc := hctx s' st' h'
  have hD : Declared st' = Declared st₀ := by
    funext q
    unfold Declared
    rw [h'.2.1, h'.2.2]
  rw [← useRel_congr h'.2.1 h'.2.2]
  exact emitForm_mirrors' grec lrec hc.rel hc.uses hc.abbrs d (hD ▸ hU d hd) []

/-- The state the declarations of a template's fresh arguments are emitted into, written in Geb,
holds Lean's. -/
theorem genericStart_rel {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {s : ModSt} {st : ElabState} (h : StRel RR MR s st) :
    StRel RR MR (GebBoot.«Modules.mkSt» (GebBoot.«Modules.stVis» s) [] (GebBoot.«Modules.stReg» s)
      (GebBoot.«Modules.stEx» s) (GebBoot.«Modules.stMem» s) (GebBoot.«Modules.stMods» s)
      (GebBoot.«Modules.pxMk» (GebBoot.«Modules.pxPolys» (GebBoot.«Modules.stPx» s))
        (GebBoot.«Modules.pxInsts» (GebBoot.«Modules.stPx» s))
        (GebBoot.«Modules.pxAbbrs» (GebBoot.«Modules.stPx» s)) (leaf 1)
        (GebBoot.«Modules.pxFound» (GebBoot.«Modules.stPx» s))))
      { st with out := [], generic := true } := by
  refine ⟨rfl, h.vis, rfl, h.reg, h.ex, h.mem, h.mods, ?_, ?_, ?_, ?_, ?_, ?_, h.px.bare⟩
  · change PolyRel (Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 0)) _
    rw [child_pxMk]
    exact h.px.polys
  · change DeclRel (Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 0)) _
    rw [child_pxMk]
    exact h.px.decls
  · intro i
    change GebBoot.«Prelude.isSome» (GebBoot.«Trie.find» (nameTree i)
      (Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 1))) = _
    rw [child_pxMk]
    exact h.px.insts i
  · change AbbrRel (Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 2)) _
    rw [child_pxMk]
    exact h.px.abbrs
  · change Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 3) = _
    rw [child_pxMk]
    rfl
  · change Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 4) = _
    rw [child_pxMk]
    exact h.px.found

/-- {name}`Geb.Kernel.genericOf` as the emission of the fresh arguments' declarations followed
by the instantiation at them. -/
theorem genericOf_eq (lrec : ElabK) (st : ElabState) (params : List SExp) (exports : List Ident)
    (forms : List SExp) (scope : Visible) (path : Ident) :
    genericOf lrec st params exports forms scope path =
      (((params.zip (params.zipIdx.map fun q ↦ genericArg q.1 q.2)).filterMap
        (genericDecl (((params.zip (params.zipIdx.map fun q ↦ genericArg q.1 q.2)).filterMap
          fun q ↦ do pure ((← (← q.1.children[1]?).label), ← q.2.label)) ++ scope)
          st.polys)).foldlM (fun acc d ↦ emitForm lrec acc d)
        { st with out := [], generic := true } >>= fun st1 ↦
        instantiate lrec st1 params exports forms scope
          (path ++ '%' :: ['g', 'e', 'n', 'e', 'r', 'i', 'c'])
          (params.zipIdx.map fun q ↦ genericArg q.1 q.2) >>= fun st2 ↦
        pure (slist (atom ['%', 'g', 'e', 'n', 'e', 'r', 'i', 'c'] :: st2.out), st2.users)) :=
  rfl

/-- The emission of the fresh arguments' declarations followed by the instantiation at them,
written in Geb, mirrors Lean's, where the instantiation is skipped after a failed emission. -/
theorem emitInst_mirrors {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {grec : Tree → ModSt → Tree → ModSt} {lrec : ElabK}
    {Q : ElabState → Prop}
    (hQ : ∀ st st', st'.polys = st.polys → st'.decls = st.decls → Q st → Q st')
    {s : ModSt} {st : ElabState} (h : StRel RR MR s st) (hq : Q st)
    (hctx : ∀ s' st', UseRel RR MR st s' st' → EmitCtx RR MR grec lrec s' st')
    (ds : List SExp) (hU : ∀ d ∈ ds, UsesIn (Declared st) d)
    (d : Tree) (params : List SExp) (exports : List Ident) (forms : List SExp) (scope : Visible)
    (hd0 : Const.children (Const.child d (leaf 0)) = params.map sexpTree)
    (hd1 : Const.children (Const.child d (leaf 1)) = exports.map nameTree)
    (hd2 : Const.children (Const.child d (leaf 2)) = forms.map sexpTree)
    (hd3 : VisRel (Const.child d (leaf 3)) scope)
    (hps : ∀ p ∈ params, Plain p ∧ p.label = none) (inst : Ident) (args : List SExp)
    (hargs : ∀ a ∈ args, Plain a) (hl : params.length ≤ args.length)
    (hrec : ∀ f ∈ forms, ∀ s' st', StRel RR MR s' st' → Q st' →
      Mirrors (fun s a ↦ StRel RR MR s a ∧ Q a) (grec (nameTree inst) s' (sexpTree f))
        (lrec inst st' f))
    (hfail : ∀ s' e, s'.1 = leaf 0 → (grec (nameTree inst) s' e).1 = leaf 0) :
    Mirrors (fun s a ↦ StRel RR MR s a ∧ Q a)
      ((fun s1 ↦ if s1.1.label ≠ 0 then
          GebBoot.«Modules.instantiate» grec s1 d (nameTree inst) (args.map sexpTree)
        else GebBoot.«Modules.stFail»)
        ((ds.map outTree).foldl (fun acc f ↦ GebBoot.«Modules.emitForm» grec acc f [])
          (GebBoot.«Modules.mkSt» (GebBoot.«Modules.stVis» s) [] (GebBoot.«Modules.stReg» s)
            (GebBoot.«Modules.stEx» s) (GebBoot.«Modules.stMem» s) (GebBoot.«Modules.stMods» s)
            (GebBoot.«Modules.pxMk» (GebBoot.«Modules.pxPolys» (GebBoot.«Modules.stPx» s))
              (GebBoot.«Modules.pxInsts» (GebBoot.«Modules.stPx» s))
              (GebBoot.«Modules.pxAbbrs» (GebBoot.«Modules.stPx» s)) (leaf 1)
              (GebBoot.«Modules.pxFound» (GebBoot.«Modules.stPx» s))))))
      (ds.foldlM (fun acc d ↦ emitForm lrec acc d) { st with out := [], generic := true } >>=
        fun st1 ↦ instantiate lrec st1 params exports forms scope inst args) := by
  refine mirrors_bind (fun s1 ↦ if s1.1.label ≠ 0 then
      GebBoot.«Modules.instantiate» grec s1 d (nameTree inst) (args.map sexpTree)
    else GebBoot.«Modules.stFail»)
    (emitFold_mirrors hctx ds hU ⟨genericStart_rel h, rfl, rfl⟩) (fun s1 st1 _ hok h1 ↦ ?_)
    (fun s1 hs1 ↦ by
      rw [hs1, label_leaf, ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h rfl)]
      rfl)
  rw [hok, label_leaf, ite_eq_left_of_eq_true _ _ (eq_true Nat.one_ne_zero)]
  exact instantiate_mirrors hQ h1.1 (hQ st st1 h1.2.1 h1.2.2 hq)
    (fun s' st' h' ↦ hctx s' st' (useRel_congr h1.2.1 h1.2.2 ▸ h')) d params exports forms scope
    hd0 hd1 hd2 hd3 hps inst args hargs hl hrec hfail

/-- {name}`Geb.Kernel.bindParam` rejects a parameter that {lit}`wellParam` rejects. -/
theorem bindParam_illFormed (lrec : ElabK) (inst : Ident) (I : Visible) (st : ElabState)
    (p arg : SExp) (hw : wellParam p = false) : ∃ e, bindParam lrec inst I st p arg = .error e := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, p = RoseTree.node a cs :=
    ⟨_, _, (RoseTree.node_label_children p).symm⟩
  unfold bindParam
  rw [RoseTree.children_node]
  rcases cs with _ | ⟨p0, _ | ⟨sig, _ | ⟨c3, cs⟩⟩⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · obtain ⟨b, ds, rfl⟩ : ∃ b ds, sig = RoseTree.node b ds :=
      ⟨_, _, (RoseTree.node_label_children sig).symm⟩
    rcases b with _ | b
    · rcases ds with _ | ⟨x, _ | ⟨xs, _ | ⟨res, _ | ⟨c4, ds⟩⟩⟩⟩
      · exact ⟨_, by simp only [RoseTree.label_node, RoseTree.children_node]; rfl⟩
      · exact ⟨_, by simp only [RoseTree.label_node, RoseTree.children_node]; rfl⟩
      · simp only [wellParam, RoseTree.children_node, RoseTree.label_node,
          Bool.true_eq_false] at hw
      · simp only [wellParam, RoseTree.children_node, RoseTree.label_node,
          Option.isNone_eq_false_iff, Option.isSome_iff_exists] at hw
        obtain ⟨l, hl⟩ := hw
        simp only [RoseTree.children_node, RoseTree.label_node, hl, Option.isSome_some]
        cases x.label
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      · exact ⟨_, by simp only [RoseTree.label_node, RoseTree.children_node]; rfl⟩
    · simp only [wellParam, RoseTree.children_node, RoseTree.label_node,
        Bool.true_eq_false] at hw
  · exact ⟨_, rfl⟩

/-- The binding written in Geb of a parameter that {lit}`wellParam` rejects fails. -/
theorem bindParam_illFormed_fail (grec : Tree → ModSt → Tree → ModSt) (inst imp : Tree)
    (s : ModSt) (p : SExp) (hp : Plain p) (hl : p.label = none) (hw : wellParam p = false)
    (arg : Tree) : (GebBoot.«Modules.bindParam» grec inst imp s (sexpTree p) arg).1 = leaf 0 := by
  by_cases h0 : s.1.label = 0
  · unfold GebBoot.«Modules.bindParam»
    rw [ite_eq_right_of_eq_false (Const.eq (Const.arity (sexpTree p)) (leaf 2)) (leaf 0)
      (eq_false fun h ↦ h h0), label_leaf, ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h rfl)]
    rfl
  obtain ⟨cs, rfl⟩ : ∃ cs, p = slist cs :=
    ⟨p.children, (RoseTree.node_label_children p).symm.trans (by rw [hl]; rfl)⟩
  rcases cs with _ | ⟨p0, _ | ⟨sig, _ | ⟨c3, cs⟩⟩⟩
  · rw [bindParam_len grec _ imp h0 _ (by rw [List.length_nil]; decide)]
    rfl
  · rw [bindParam_len grec _ imp h0 _ (by rw [List.length_singleton]; decide)]
    rfl
  · have hsig := ((plain_node _ _).mp hp).2 sig (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨b, ds, rfl⟩ : ∃ b ds, sig = RoseTree.node b ds :=
      ⟨_, _, (RoseTree.node_label_children sig).symm⟩
    rcases b with _ | b
    · rw [show RoseTree.node none ds = slist ds from rfl]
      rcases ds with _ | ⟨x, _ | ⟨xs, _ | ⟨res, _ | ⟨c4, ds⟩⟩⟩⟩
      · rw [bindParam_other grec _ imp h0 p0 _ rfl rfl]
        rfl
      · rw [bindParam_other grec _ imp h0 p0 _ rfl rfl]
        rfl
      · simp only [wellParam, slist, RoseTree.children_node, RoseTree.label_node,
          Bool.true_eq_false] at hw
      · simp only [wellParam, slist, RoseTree.children_node, RoseTree.label_node] at hw
        rw [bindParam_opFail grec _ imp h0 p0 x xs res (by rw [hw, Bool.and_false])]
        rfl
      · rw [bindParam_other grec _ imp h0 p0 _ rfl rfl]
        rfl
    · simp only [wellParam, slist, RoseTree.children_node, RoseTree.label_node,
        Bool.true_eq_false] at hw
  · rw [bindParam_len grec _ imp h0 _ (by simp only [List.length_cons]; omega)]
    rfl

/-- A monadic fold fails where one of its steps fails from every state. -/
theorem foldlM_error {α β : Type} (g : β → α → Elab β) (q : α)
    (hg : ∀ b, ∃ e, g b q = .error e) :
    ∀ (l : List α), q ∈ l → ∀ b, ∃ e, l.foldlM g b = .error e := by
  refine List.rec (fun h ↦ absurd h List.not_mem_nil) (fun x l ih hq b ↦ ?_)
  rw [List.foldlM_cons]
  rcases List.mem_cons.mp hq with rfl | hq
  · obtain ⟨e, he⟩ := hg b
    exact ⟨e, by rw [he]; rfl⟩
  · cases g b x with
    | error e => exact ⟨e, rfl⟩
    | ok b' => exact ih hq b'

/-- A left fold written in Geb fails where one of its steps fails from every state and a failed
state stays failed. -/
theorem foldl_failAt {β : Type} (f : ModSt → β → ModSt) (q : β) (hq : ∀ s, (f s q).1 = leaf 0)
    (hfail : ∀ s b, s.1 = leaf 0 → (f s b).1 = leaf 0) :
    ∀ (l : List β), q ∈ l → ∀ s, (l.foldl f s).1 = leaf 0 := by
  have hstay : ∀ (l : List β) (s : ModSt), s.1 = leaf 0 → (l.foldl f s).1 = leaf 0 :=
    fun l ↦ List.rec (fun _ h ↦ h) (fun b l ih s h ↦ by
      rw [List.foldl_cons]
      exact ih _ (hfail s b h)) l
  refine List.rec (fun h ↦ absurd h List.not_mem_nil) (fun x l ih hm s ↦ ?_)
  rw [List.foldl_cons]
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hstay l _ (hq s)
  · exact ih hm _

/-- A parameter has a partner among at least as many arguments. -/
theorem mem_zip_of_mem {α β : Type} {xs : List α} {ys : List β} (hl : xs.length ≤ ys.length)
    {x : α} (hx : x ∈ xs) : ∃ y, (x, y) ∈ xs.zip ys := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hz : i < (xs.zip ys).length := by
    rw [List.length_zip]
    exact Nat.lt_min.mpr ⟨hi, Nat.lt_of_lt_of_le hi hl⟩
  exact ⟨ys[i]'(Nat.lt_of_lt_of_le hi hl), by rw [← List.getElem_zip]; exact List.getElem_mem hz⟩

/-- A template's instance fails in Geb and in Lean where a parameter is one {lit}`wellParam`
rejects. -/
theorem instantiate_illFormed (grec : Tree → ModSt → Tree → ModSt) (lrec : ElabK) (s : ModSt)
    (st : ElabState) (d : Tree) (params : List SExp) (exports : List Ident) (forms : List SExp)
    (scope : Visible) (hd0 : Const.children (Const.child d (leaf 0)) = params.map sexpTree)
    (hd2 : Const.children (Const.child d (leaf 2)) = forms.map sexpTree)
    (hps : ∀ p ∈ params, Plain p ∧ p.label = none) (p : SExp) (hp : p ∈ params)
    (hw : wellParam p = false) (inst : Ident) (args : List SExp)
    (hl : params.length ≤ args.length)
    (hfail : ∀ s' e, s'.1 = leaf 0 → (grec (nameTree inst) s' e).1 = leaf 0) :
    (GebBoot.«Modules.instantiate» grec s d (nameTree inst) (args.map sexpTree)).1 = leaf 0 ∧
      ∃ e, instantiate lrec st params exports forms scope inst args = .error e := by
  obtain ⟨a, ha⟩ := mem_zip_of_mem hl hp
  constructor
  · unfold GebBoot.«Modules.instantiate»
    rw [hd0, hd2, elabForms_eq]
    refine foldl_fail grec _ hfail _ _ ?_
    rw [foldr_zip (fun acc p a ↦ GebBoot.«Modules.bindParam» grec (nameTree inst)
        (GebBoot.«Modules.stVis» s) acc p a)
        (args.map sexpTree) (params.map sexpTree) 0 _
        (by rw [List.length_map, List.length_map, Nat.add_zero]; exact hl),
      List.drop_zero, List.zip_map]
    rw [List.foldl_map]
    exact foldl_failAt _ (p, a) (fun s' ↦ bindParam_illFormed_fail grec _ _ s' p (hps p hp).1
      (hps p hp).2 hw _) (fun s' b hs ↦ bindParam_fail grec _ _ s' _ _ hs) _ ha _
  · unfold instantiate
    obtain ⟨e, he⟩ := foldlM_error
      (fun acc (q : SExp × SExp) ↦ bindParam lrec inst st.vis acc q.1 q.2) (p, a)
      (fun b ↦ bindParam_illFormed lrec inst st.vis b p a hw) _ ha
      { st with vis := scope, exports := exports, members := [] }
    exact ⟨e, by rw [he]; rfl⟩

/-- The result of a template's instance at opaque arguments, written in Geb, is Lean's where the
instances mirror each other. -/
theorem genericResult_eq {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {Q : ElabState → Prop} {t : ModSt}
    {x : Elab ElabState} (hm : Mirrors (fun s a ↦ StRel RR MR s a ∧ Q a) t x) :
    (if t.1.label ≠ 0 then
        GebBoot.«Prelude.some» (GebBoot.«Modules.mkList» (GebBoot.«Modules.aGeneric» ::
          GebBoot.«Prelude.reverse» (GebBoot.«Modules.stOut» t)))
      else GebBoot.«Prelude.none») =
      encOpt ((x >>= fun st2 ↦ pure (slist (atom ['%', 'g', 'e', 'n', 'e', 'r', 'i', 'c'] ::
        st2.out), st2.users)).toOption.map fun r ↦ sexpTree r.1) := by
  cases x with
  | error e =>
    change t.1 = leaf 0 at hm
    rw [hm, label_leaf, ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h rfl)]
    rfl
  | ok st2 =>
    rw [hm.1, label_leaf, ite_eq_left_of_eq_true _ _ (eq_true Nat.one_ne_zero), hm.2.1.out,
      reverse_eq, List.reverse_reverse]
    change _ = RoseTree.node 1 [sexpTree (slist (atom _ :: st2.out))]
    rw [sexpTree_slist, List.map_cons]
    rfl

/-- A template's instance at opaque arguments written in Geb is
{name}`Geb.Kernel.genericOf`'s, where the parameters are lists as the reader writes them that
{name}`Geb.Kernel.bindParam` reads, given elaborations of the template's forms that mirror each
other. -/
theorem genericOf_mirrors {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {grec : Tree → ModSt → Tree → ModSt} {lrec : ElabK}
    {Q : ElabState → Prop}
    (hQ : ∀ st st', st'.polys = st.polys → st'.decls = st.decls → Q st → Q st')
    {s : ModSt} {st : ElabState} (h : StRel RR MR s st) (hq : Q st)
    (hctx : ∀ s' st', UseRel RR MR st s' st' → EmitCtx RR MR grec lrec s' st')
    (d : Tree) (params : List SExp) (exports : List Ident) (forms : List SExp) (scope : Visible)
    (hd0 : Const.children (Const.child d (leaf 0)) = params.map sexpTree)
    (hd1 : Const.children (Const.child d (leaf 1)) = exports.map nameTree)
    (hd2 : Const.children (Const.child d (leaf 2)) = forms.map sexpTree)
    (hd3 : VisRel (Const.child d (leaf 3)) scope)
    (hps : ∀ p ∈ params, Plain p ∧ p.label = none ∧ wellParam p = true) (path : Ident)
    (hrec : ∀ f ∈ forms, ∀ s' st', StRel RR MR s' st' → Q st' →
      Mirrors (fun s a ↦ StRel RR MR s a ∧ Q a)
        (grec (nameTree (path ++ '%' :: ['g', 'e', 'n', 'e', 'r', 'i', 'c'])) s' (sexpTree f))
        (lrec (path ++ '%' :: ['g', 'e', 'n', 'e', 'r', 'i', 'c']) st' f))
    (hfail : ∀ s' e, s'.1 = leaf 0 →
      (grec (nameTree (path ++ '%' :: ['g', 'e', 'n', 'e', 'r', 'i', 'c'])) s' e).1 = leaf 0) :
    GebBoot.«Modules.genericOf» grec s d (nameTree path) =
      encOpt ((genericOf lrec st params exports forms scope path).toOption.map
        fun r ↦ sexpTree r.1) := by
  have hps' : ∀ p ∈ params, p.label = none := fun p hp ↦ (hps p hp).2.1
  unfold GebBoot.«Modules.genericOf»
  dsimp only
  have hV := visRel_putAll hd3
    ((params.zip (params.zipIdx.map fun q ↦ genericArg q.1 q.2)).filterMap fun q ↦ do
      pure ((← (← q.1.children[1]?).label), ← q.2.label))
  have hP : PolyRel (GebBoot.«Modules.stPolys» s) st.polys := h.px.polys
  rw [hd0, genericSorts_eq params hps', genericDecls_eq hV hP params hps,
    genericArgs_eq params hps', foldr_cps, genericOf_eq, ← bind_assoc,
    show (37 : ℕ) = '%'.toNat from rfl,
    show mk 0 [leaf 103, leaf 101, leaf 110, leaf 101, leaf 114, leaf 105, leaf 99] =
      nameTree ['g', 'e', 'n', 'e', 'r', 'i', 'c'] from rfl, nameCat_eq]
  have hU : ∀ x ∈ (params.zip (params.zipIdx.map fun q ↦ genericArg q.1 q.2)).filterMap
      (genericDecl (((params.zip (params.zipIdx.map fun q ↦ genericArg q.1 q.2)).filterMap
        fun q ↦ do pure ((← (← q.1.children[1]?).label), ← q.2.label)) ++ scope) st.polys),
      UsesIn (Declared st) x := by
    intro x hx
    obtain ⟨q, hq, hqx⟩ := List.mem_filterMap.mp hx
    obtain ⟨hq1, hq2⟩ := List.of_mem_zip hq
    obtain ⟨r, -, hr⟩ := List.mem_map.mp hq2
    have hc := hctx _ _ ⟨genericStart_rel h, rfl, rfl⟩
    exact genericDecl_usesIn (fun c hc' ↦ usesIn_rename' hc _ c hc' .type []) q
      (hps q.1 hq1).1 (by rw [← hr]; exact usesIn_atom _ _) x hqx
  have hm := emitInst_mirrors hQ h hq hctx _ hU d params exports forms scope hd0 hd1 hd2 hd3
    (fun p hp ↦ ⟨(hps p hp).1, (hps p hp).2.1⟩) (path ++ '%' :: ['g', 'e', 'n', 'e', 'r', 'i', 'c'])
    (params.zipIdx.map fun q ↦ genericArg q.1 q.2)
    (fun a ha ↦ by
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp ha
      exact (plain_node _ _).mpr ⟨fun _ _ ↦ rfl, fun _ h ↦ absurd h List.not_mem_nil⟩)
    (by rw [List.length_map, List.length_zipIdx]) hrec hfail
  exact genericResult_eq hm

/-- A list some member of which a test rejects has a member it rejects. -/
theorem exists_of_all_false {α : Type} {f : α → Bool} :
    ∀ {l : List α}, l.all f = false → ∃ x ∈ l, f x = false := by
  intro l
  refine List.rec (fun h ↦ nomatch h) (fun x l ih h ↦ ?_) l
  rw [List.all_cons] at h
  cases hx : f x
  · exact ⟨x, List.mem_cons_self, hx⟩
  · rw [hx, Bool.true_and] at h
    obtain ⟨y, hy, hfy⟩ := ih h
    exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

/-- A template's instance at opaque arguments written in Geb is
{name}`Geb.Kernel.genericOf`'s, where the parameters are lists, given elaborations of the
template's forms that mirror each other: both fail where a parameter is one that
{name}`Geb.Kernel.bindParam` rejects. -/
theorem genericOf_eq_encOpt {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {grec : Tree → ModSt → Tree → ModSt} {lrec : ElabK}
    {Q : ElabState → Prop}
    (hQ : ∀ st st', st'.polys = st.polys → st'.decls = st.decls → Q st → Q st')
    {s : ModSt} {st : ElabState} (h : StRel RR MR s st) (hq : Q st)
    (hctx : ∀ s' st', UseRel RR MR st s' st' → EmitCtx RR MR grec lrec s' st')
    (d : Tree) (params : List SExp) (exports : List Ident) (forms : List SExp) (scope : Visible)
    (hd0 : Const.children (Const.child d (leaf 0)) = params.map sexpTree)
    (hd1 : Const.children (Const.child d (leaf 1)) = exports.map nameTree)
    (hd2 : Const.children (Const.child d (leaf 2)) = forms.map sexpTree)
    (hd3 : VisRel (Const.child d (leaf 3)) scope)
    (hps : ∀ p ∈ params, Plain p ∧ p.label = none) (path : Ident)
    (hrec : ∀ f ∈ forms, ∀ s' st', StRel RR MR s' st' → Q st' →
      Mirrors (fun s a ↦ StRel RR MR s a ∧ Q a)
        (grec (nameTree (path ++ '%' :: ['g', 'e', 'n', 'e', 'r', 'i', 'c'])) s' (sexpTree f))
        (lrec (path ++ '%' :: ['g', 'e', 'n', 'e', 'r', 'i', 'c']) st' f))
    (hfail : ∀ s' e, s'.1 = leaf 0 →
      (grec (nameTree (path ++ '%' :: ['g', 'e', 'n', 'e', 'r', 'i', 'c'])) s' e).1 = leaf 0) :
    GebBoot.«Modules.genericOf» grec s d (nameTree path) =
      encOpt ((genericOf lrec st params exports forms scope path).toOption.map
        fun r ↦ sexpTree r.1) := by
  cases hall : params.all wellParam
  · obtain ⟨p, hp, hw⟩ := exists_of_all_false hall
    have hl : params.length ≤ (params.zipIdx.map fun q ↦ genericArg q.1 q.2).length := by
      rw [List.length_map, List.length_zipIdx]
    have hg : ∀ s1, (if s1.1.label ≠ 0 then
          GebBoot.«Modules.instantiate» grec s1 d
            (nameTree (path ++ '%' :: ['g', 'e', 'n', 'e', 'r', 'i', 'c']))
            ((params.zipIdx.map fun q ↦ genericArg q.1 q.2).map sexpTree)
        else GebBoot.«Modules.stFail»).1 = leaf 0 := by
      intro s1
      by_cases h0 : s1.1.label ≠ 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
        exact (instantiate_illFormed grec lrec s1 st d params exports forms scope hd0 hd2 hps p
          hp hw _ _ hl hfail).1
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
        rfl
    unfold GebBoot.«Modules.genericOf»
    dsimp only
    rw [hd0, genericArgs_eq params fun p hp ↦ (hps p hp).2,
      show (37 : ℕ) = '%'.toNat from rfl,
      show mk 0 [leaf 103, leaf 101, leaf 110, leaf 101, leaf 114, leaf 105, leaf 99] =
        nameTree ['g', 'e', 'n', 'e', 'r', 'i', 'c'] from rfl, nameCat_eq, hg, label_leaf,
      ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h rfl), genericOf_eq]
    cases List.foldlM (fun acc d ↦ emitForm lrec acc d) { st with out := [], generic := true }
        ((params.zip (params.zipIdx.map fun q ↦ genericArg q.1 q.2)).filterMap
          (genericDecl (((params.zip (params.zipIdx.map fun q ↦ genericArg q.1 q.2)).filterMap
            fun q ↦ do pure ((← (← q.1.children[1]?).label), ← q.2.label)) ++ scope)
            st.polys)) with
    | error e => rfl
    | ok st1 =>
      obtain ⟨e, he⟩ := (instantiate_illFormed grec lrec s st1 d params exports forms scope hd0
        hd2 hps p hp hw (path ++ '%' :: ['g', 'e', 'n', 'e', 'r', 'i', 'c']) _ hl hfail).2
      change GebBoot.«Prelude.none» = encOpt ((instantiate lrec st1 params exports forms scope
        _ _ >>= _).toOption.map _)
      rw [he]
      rfl
  · exact genericOf_mirrors hQ h hq hctx d params exports forms scope hd0 hd1 hd2 hd3
      (fun p hp ↦ ⟨(hps p hp).1, (hps p hp).2, List.all_eq_true.mp hall p hp⟩) path hrec hfail

end GebTests.Prototypes.Kernel.ParamMirror

end
