/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebTests.Prototypes.Kernel.TemplateMirror

set_option doc.verso true

/-!
# The elaboration of declarations with type parameters written in Geb

The elaboration of a declaration with type parameters in the elaboration of modules written in
Geb, {lit}`bootstrap/modules.geb`, in the Lean the bootstrap compiler emits ({lit}`GebBoot`),
agrees with that of {name}`Geb.Kernel.elabDecl` in {lit}`Geb/Prototypes/Kernel/Modules.lean`,
given elaborations of uses that mirror each other.

A constructor's name is put in the trie of names declared with type parameters, where Geb also
holds the declarations themselves; both elaborations reject a constructor that takes the name of
another declaration with type parameters ({lit}`ctorClash`), so that no constructor's entry
replaces a declaration's.

## Main definitions

* {lit}`ctorClash` — whether a constructor of a datatype takes the name of another declaration
  with type parameters.
* {lit}`UsesAt` — the elaborations of a declaration's use at opaque arguments mirror each other.
* {lit}`PolyExt` — a state extends another by a declaration with type parameters.
* {lit}`DeclsOk` — the declarations with type parameters of a state are in the domain
  {lit}`Plain`, each has a type parameter, and each name declared with them denotes one.

## Main statements

* {lit}`polyBody_mirrors` — the declaration of a name with type parameters, and its elaboration
  at opaque arguments, mirror Lean's.
* {lit}`elabDeclNames_mirrors` — the elaboration of a declaration whose name is a name over type
  parameters mirrors Lean's.
* {lit}`declsOk_ext` — a declaration with type parameters keeps {lit}`DeclsOk`.
* {lit}`elabDecl_mirrors` — the elaboration of a declaration mirrors Lean's and keeps
  {lit}`DeclsOk`.

## Tags

modules, declarations, type parameters, agreement, mirror
-/

@[expose] public section

namespace GebTests.Prototypes.Kernel.PolyMirror

open Geb Geb.Kernel Document GebTests.Prototypes.Kernel.ModulesMirror
  GebTests.Prototypes.Kernel.SerializeMirror GebTests.Prototypes.Kernel.TrieMirror
  GebTests.Prototypes.Kernel.InstancesMirror GebTests.Prototypes.Kernel.StateMirror
  GebTests.Prototypes.Kernel.DeclMirror GebTests.Prototypes.Kernel.ImportMirror
  GebTests.Prototypes.Kernel.StepMirror GebTests.Prototypes.Kernel.ParamMirror
  GebTests.Prototypes.Kernel.TemplateMirror
open Geb.Kernel.ModulesTests (sexpTree)
open Geb.FreeTopos.Internal.Encode (encOpt)
open scoped FinEnum

/-! ## Entries put in a trie -/

/-- A trie in which a child is set has a child. -/
theorem arity_setChild (t x : Tree) (i : ℕ) :
    (Const.arity (GebBoot.«Trie.setChild» t (leaf i) x)).label ≠ 0 := by
  change (Const.arity (Const.node (leaf 0) (GebBoot.«Trie.setAt» t.children (leaf i) x))).label
    ≠ 0
  rw [FreeTopos.Agreement.Base.arity_eq, Const.node, RoseTree.children_node, setAt_eq,
    label_leaf, List.length_append, List.length_cons]
  omega

/-- A trie in which a name is put has a child. -/
theorem arity_put (n v t : Tree) : (Const.arity (GebBoot.«Trie.put» n v t)).label ≠ 0 := by
  rw [put_eq]
  rcases (n.children.map dig).reverse with _ | ⟨d, ds⟩
  · exact arity_setChild _ _ _
  · exact arity_setChild _ _ _

/-- A trie without children gives no name a value. -/
theorem find_of_arity (m t : Tree) (h : (Const.arity t).label = 0) :
    GebBoot.«Trie.find» m t = GebBoot.«Prelude.none» := by
  rw [FreeTopos.Agreement.Base.arity_eq, label_leaf, List.length_eq_zero_iff] at h
  have hc : ∀ i, Const.child t i = leaf 0 := fun i ↦ by rw [child_eq, h]; rfl
  have hg : ∀ ds, getPath t ds = leaf 0 ∨ ds = [] := fun ds ↦ by
    rcases ds with _ | ⟨d, ds⟩
    · exact Or.inr rfl
    · left
      change getPath (sub t d) ds = _
      rw [sub, hc, child_leaf_zero]
      exact List.rec rfl (fun d ds ih ↦ by
        change getPath (sub (leaf 0) d) ds = _
        rw [sub, child_leaf_zero, child_leaf_zero, ih]) ds
  rw [find_eq]
  rcases hg (m.children.map dig).reverse with hp | hp <;> rw [hp]
  · rfl
  · change GebBoot.«Trie.valueIn» m (ends t) = _
    rw [ends, hc]
    rfl

/-- The entry of a name in a trie of names declared with type parameters in which a name is
put. -/
theorem polyAt_put (m n v t : Tree) :
    GebBoot.«Modules.polyAt» (GebBoot.«Trie.put» n v t) m =
      if m = n then GebBoot.«Prelude.some» v else GebBoot.«Modules.polyAt» t m := by
  unfold GebBoot.«Modules.polyAt»
  rw [ite_eq_left_of_eq_true _ _ (eq_true (arity_put n v t)), find_put]
  split
  · rfl
  · split
    · rfl
    · next h => rw [find_of_arity m t (Decidable.of_not_not h)]

/-- The entry of a name in a trie of names declared with type parameters in which names are put
with one value. -/
theorem polyAt_puts (v base : Tree) (ns : List Ident) (m : Ident) :
    GebBoot.«Modules.polyAt» (ns.foldr (fun q t ↦ GebBoot.«Trie.put» (nameTree q) v t) base)
        (nameTree m) =
      if m ∈ ns then GebBoot.«Prelude.some» v else GebBoot.«Modules.polyAt» base (nameTree m) := by
  refine List.rec (by simp only [List.foldr_nil, List.not_mem_nil, ↓reduceIte]) (fun q ns ih ↦ ?_)
    ns
  rw [List.foldr_cons, polyAt_put, ih]
  by_cases hq : m = q
  · simp only [hq, ↓reduceIte, List.mem_cons_self]
  · simp only [show nameTree m ≠ nameTree q from fun e ↦ hq (nameTree_injective e), ↓reduceIte,
      List.mem_cons, hq, false_or]

/-- The lookup of a name in names given one value before others. -/
theorem lookup_map_append {α : Type} (r : α) (ns : List Ident) (P : List (Ident × α))
    (m : Ident) :
    (ns.map (·, r) ++ P).lookup m = if m ∈ ns then some r else P.lookup m := by
  refine List.rec (by simp only [List.map_nil, List.nil_append, List.not_mem_nil, ↓reduceIte])
    (fun q ns ih ↦ ?_) ns
  rw [List.map_cons, List.cons_append, List.lookup_cons, ih]
  by_cases hq : m = q
  · simp only [hq, beq_self_eq_true, List.mem_cons_self, ↓reduceIte]
  · rw [beq_false_of_ne hq]
    simp only [List.mem_cons, hq, false_or]

/-- The trie of the names declared with type parameters in which a declaration's entry is put
under its name over its constructors' references. -/
def declPuts (fl : Ident) (E : Tree) (k : ℕ) (ns : List Ident) (pl : Tree) : Tree :=
  GebBoot.«Trie.put» (nameTree fl) E (ns.foldr (fun q t ↦
    GebBoot.«Trie.put» (nameTree q) (GebBoot.«Reader.node2» (leaf 0) (leaf k) (nameTree fl)) t) pl)

theorem polyAt_declPuts (fl : Ident) (E : Tree) (k : ℕ) (ns : List Ident) (pl : Tree)
    (m : Ident) :
    GebBoot.«Modules.polyAt» (declPuts fl E k ns pl) (nameTree m) =
      if m = fl then GebBoot.«Prelude.some» E
      else if m ∈ ns then
        GebBoot.«Prelude.some» (GebBoot.«Reader.node2» (leaf 0) (leaf k) (nameTree fl))
      else GebBoot.«Modules.polyAt» pl (nameTree m) := by
  rw [declPuts, polyAt_put, polyAt_puts]
  by_cases hm : m = fl
  · simp only [hm, ↓reduceIte]
  · simp only [show nameTree m ≠ nameTree fl from fun e ↦ hm (nameTree_injective e), hm,
      ↓reduceIte]

/-- The names declared with type parameters, a declaration's and its constructors' recorded. -/
theorem polyRel_declPuts {pl : Tree} {P : Polys} (hP : PolyRel pl P) (fl : Ident) (E : Tree)
    (k : ℕ) (hE0 : Const.child E (leaf 0) = leaf k) (hE1 : Const.child E (leaf 1) = nameTree fl)
    (ns : List Ident) :
    PolyRel (declPuts fl E k ns pl) ((fl, ⟨k, fl⟩) :: ns.map (·, ⟨k, fl⟩) ++ P) := by
  refine ⟨fun m ↦ ?_, fun m ref hm ↦ ?_⟩
  · rw [polyAt_declPuts, List.cons_append, List.lookup_cons, lookup_map_append]
    by_cases h1 : m = fl
    · rw [h1, beq_self_eq_true]
      simp only [↓reduceIte]
      rfl
    · rw [beq_false_of_ne h1]
      simp only [h1, ↓reduceIte]
      by_cases h2 : m ∈ ns
      · simp only [h2, ↓reduceIte]
        rfl
      · simp only [h2, ↓reduceIte]
        exact hP.isSome m
  · rw [polyAt_declPuts]
    rw [List.cons_append, List.lookup_cons, lookup_map_append] at hm
    by_cases h1 : m = fl
    · rw [h1, beq_self_eq_true] at hm
      cases hm
      simp only [h1, ↓reduceIte]
      exact ⟨hE0, hE1⟩
    · rw [beq_false_of_ne h1] at hm
      simp only [h1, ↓reduceIte] at hm ⊢
      by_cases h2 : m ∈ ns
      · simp only [h2, ↓reduceIte] at hm ⊢
        cases hm
        exact ⟨child_node2_zero _ _, child_node2_one _ _⟩
      · simp only [h2, ↓reduceIte] at hm ⊢
        exact hP.entry m ref hm

/-- The declarations with type parameters, a declaration recorded, where no constructor's name
is declared with type parameters. -/
theorem declRel_declPuts {pl : Tree} {D : List (Ident × PolyDecl)} (hD : DeclRel pl D)
    (fl : Ident) (E : Tree) (k : ℕ) (d : PolyDecl) (hE : DeclEntry E fl d) (ns : List Ident)
    (hns : ∀ q ∈ ns, q ≠ fl → D.lookup q = none) :
    DeclRel (declPuts fl E k ns pl) ((fl, d) :: D) := by
  refine ⟨fun m hm ↦ ?_, fun m d' hm ↦ ?_⟩
  · rw [List.lookup_cons] at hm
    by_cases h1 : m = fl
    · rw [h1, beq_self_eq_true] at hm
      cases hm
    · rw [beq_false_of_ne h1] at hm
      rw [polyAt_declPuts]
      simp only [h1, ↓reduceIte]
      by_cases h2 : m ∈ ns
      · simp only [h2, ↓reduceIte]
        rfl
      · simp only [h2, ↓reduceIte]
        exact hD.none m hm
  · rw [polyAt_declPuts]
    rw [List.lookup_cons] at hm
    by_cases h1 : m = fl
    · rw [h1, beq_self_eq_true] at hm
      cases hm
      simp only [h1, ↓reduceIte]
      exact ⟨rfl, hE⟩
    · rw [beq_false_of_ne h1] at hm
      have h2 : m ∉ ns := fun h ↦ by
        rw [hns m h h1] at hm
        cases hm
      simp only [h1, h2, ↓reduceIte]
      exact hD.some m d' hm

/-! ## Constructors named as declarations -/

/-- Whether a constructor of a declaration with type parameters takes the name of another such
declaration, as {name}`Geb.Kernel.elabDecl` reads it. -/
def ctorClash (D : List (Ident × PolyDecl)) (pre fl : Ident) (cs : List (Ident × List SExp)) :
    Bool :=
  cs.any fun c ↦ qualify pre c.1 != fl && (D.lookup (qualify pre c.1)).isSome

/-- Whether a constructor takes the name of another declaration with type parameters, written in
Geb, is {lit}`ctorClash`. -/
theorem ctorClash_eq {pl : Tree} {D : List (Ident × PolyDecl)} (hD : DeclRel pl D)
    (pre fl : Ident) (cs : List (Ident × List SExp)) :
    GebBoot.«Modules.ctorClash» pl (nameTree pre) (nameTree fl) ((cs.map ctorSExp).map sexpTree)
      = ofBool (ctorClash D pre fl cs) := by
  unfold GebBoot.«Modules.ctorClash» ctorClash
  rw [Const.foldr]
  refine List.rec rfl (fun c cs ih ↦ ?_) cs
  rw [List.map_cons, List.map_cons, List.foldr_cons, ih, List.any_cons]
  dsimp only
  rw [ctorSExp, sexpTree_slist, child_eq, RoseTree.children_node, label_leaf, List.map_cons,
    List.getD_cons_zero, nameOf_atom, qualify_eq]
  unfold GebBoot.«Prelude.or»
  by_cases h1 : qualify pre c.1 = fl
  · rw [h1, show Const.equal (nameTree fl) (nameTree fl) = leaf 1 from by
      unfold Const.equal; simp only [decide_true, ofBool]; rfl]
    simp only [label_leaf, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, not_true_eq_false,
      bne_self_eq_false, Bool.false_and, Bool.false_or]
  · rw [show Const.equal (nameTree (qualify pre c.1)) (nameTree fl) = leaf 0 from by
      unfold Const.equal
      simp only [show nameTree (qualify pre c.1) ≠ nameTree fl from
        fun e ↦ h1 (nameTree_injective e), decide_false, ofBool]
      rfl]
    rw [show (qualify pre c.1 != fl) = true from bne_iff_ne.mpr h1, Bool.true_and]
    simp only [label_leaf, ne_eq, not_true_eq_false, ↓reduceIte]
    cases hq : D.lookup (qualify pre c.1) with
    | none =>
      have hn := hD.none _ hq
      simp only [ne_eq] at hn
      rw [hn]
      simp only [↓reduceIte, not_true_eq_false, Option.isSome_none, Bool.false_or]
    | some d =>
      obtain ⟨hs, he⟩ := hD.some _ d hq
      rw [hs, he.label, show Const.eq (leaf 1) (leaf 1) = leaf 1 from rfl]
      simp only [label_leaf, one_ne_zero, not_false_eq_true, ↓reduceIte,
        Option.isSome_some, Bool.true_or]
      rfl

/-! ## The instance at opaque arguments -/

/-- The opaque argument of a declaration's parameter at a position. -/
def sortArg (i : ℕ) : SExp := atom ('%' :: 't' :: Csexp.decOf i)

/-- The opaque arguments of a declaration's parameters written in Geb are
{name}`Geb.Kernel.elabDecl`'s. -/
theorem sortArgs_eq (xs : List Tree) :
    GebBoot.«Modules.sortArgs» xs = ((List.range xs.length).map sortArg).map sexpTree := by
  unfold GebBoot.«Modules.sortArgs»
  rw [SerializeMirror.length_eq, foldr_count (fun x ↦ Const.node (leaf 1)
    (leaf 37 :: leaf 116 :: GebBoot.«Typing.decimalChars» x)) _ _ le_rfl, Nat.sub_self,
    List.range_eq_range', List.map_map]
  refine List.map_congr_left fun i _ ↦ ?_
  rw [Function.comp_apply, sortArg, sexpTree_atom, decimalChars_eq]
  rfl

/-- The form declaring an opaque argument a sort. -/
def sortForm (a : SExp) : SExp := slist [atom ['%', 's', 'o', 'r', 't'], a]

/-- The forms declaring opaque arguments sorts written in Geb are
{name}`Geb.Kernel.elabDecl`'s. -/
theorem sortForms_eq (as : List SExp) :
    Const.foldr (fun a acc ↦
      GebBoot.«Modules.mkList» (GebBoot.«Modules.aSort» :: GebBoot.«Prelude.single» a) :: acc)
      [] (as.map sexpTree) = (as.map sortForm).map sexpTree := by
  rw [Const.foldr]
  refine List.rec rfl (fun a as ih ↦ ?_) as
  rw [List.map_cons, List.foldr_cons, ih, List.map_cons, List.map_cons, sortForm,
    ← mkList_sexpTree]
  rfl

/-- The references of a declaration's constructors put in the trie of the names declared with
type parameters written in Geb, under their qualified names. -/
theorem ctorPuts_eq (pre : Ident) (cs : List (Ident × List SExp)) (v base : Tree) :
    Const.foldr (fun c t ↦ GebBoot.«Trie.put» (GebBoot.«Modules.qualify» (nameTree pre)
        (GebBoot.«Reader.nameOf» (Const.child c (leaf 0)))) v t) base
      ((cs.map ctorSExp).map sexpTree) =
      (cs.map fun c ↦ qualify pre c.1).foldr (fun q t ↦ GebBoot.«Trie.put» (nameTree q) v t)
        base := by
  rw [Const.foldr]
  refine List.rec rfl (fun c cs ih ↦ ?_) cs
  rw [List.map_cons, List.map_cons, List.foldr_cons, ih, List.map_cons, List.foldr_cons,
    ctorSExp, sexpTree_slist, child_eq, RoseTree.children_node, label_leaf, List.map_cons,
    List.getD_cons_zero, nameOf_atom, qualify_eq]

/-- The references of a declaration's constructors, under their qualified names. -/
def ctorRefs (pre : Ident) (ref : PolyRef) (ctors : List (Ident × List SExp)) : Polys :=
  ctors.map fun c ↦ (qualify pre c.1, ref)

/-- A relation mirrored is mirrored by any relation it implies. -/
theorem mirrors_mono {α : Type} {R R' : ModSt → α → Prop} (hR : ∀ s a, R s a → R' s a)
    {s : ModSt} {x : Elab α} (h : Mirrors R s x) : Mirrors R' s x := by
  cases x with
  | error e => exact h
  | ok a => exact ⟨h.1, hR s a h.2⟩

/-- A state with its emitted forms replaced, written in Geb, holds Lean's. -/
theorem withOut_rel {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {s : ModSt} {st st' : ElabState}
    (h : StRel RR MR s st) (hv : st'.vis = st.vis) (hr : st'.reg = st.reg)
    (he : st'.exports = st.exports) (hm : st'.members = st.members) (hd : st'.mods = st.mods)
    (hp : st'.polys = st.polys) (hD : st'.decls = st.decls) (hi : st'.insts = st.insts)
    (ha : st'.abbrs = st.abbrs) (hg : st'.generic = st.generic)
    (hf : st'.instances = st.instances) :
    StRel RR MR (GebBoot.«Modules.withOut» s ((st'.out.map sexpTree).reverse)) st' :=
  ⟨rfl, hv ▸ h.vis, rfl, hr ▸ h.reg, he ▸ h.ex, hm ▸ h.mem, hd ▸ h.mods,
    pxRel_withState h.px hp hD hi ha hg hf⟩

/-- The instance at opaque arguments of a declaration with type parameters recorded in a state,
by {name}`Geb.Kernel.elabDecl`: at the use given, its opaque arguments declared sorts. -/
def leanPolyTail (rec : ElabK) (st3 : ElabState) (fl : Ident) (sorts : List SExp) :
    Elab ElabState :=
  if st3.generic then rec [] { st3 with out := st3.out ++ sorts.map sortForm }
    (RoseTree.node (some fl) sorts)
  else do
    let g ← rec [] { st3 with out := [], generic := true } (RoseTree.node (some fl) sorts)
    pure { st3 with
      out := st3.out ++
        [slist (atom ['%', 'g', 'e', 'n', 'e', 'r', 'i', 'c'] :: sorts.map sortForm ++ g.out)]
      users := g.users }

/-- The elaboration of a declaration with type parameters by {name}`Geb.Kernel.elabDecl`, once
its names are declared and no constructor takes another declaration's name: its entry and its
constructors' recorded, and its instance at opaque arguments elaborated. -/
def leanPolyBody (rec : ElabK) (pre : Ident) (st2 : ElabState) (kw : SExp) (fl : Ident)
    (params : List Ident) (rest : List SExp) (ctors : List (Ident × List SExp))
    (scope : Visible) : Elab ElabState :=
  leanPolyTail rec { st2 with
    polys := (fl, ⟨params.length, fl⟩) :: ctorRefs pre ⟨params.length, fl⟩ ctors ++ st2.polys
    decls := (fl, (⟨params, kw, rest, scope, pre⟩ : PolyDecl)) :: st2.decls } fl
    ((List.range params.length).map sortArg)

/-- The instance at opaque arguments of a declaration with type parameters recorded in a state,
written in Geb. -/
def gebPolyTail (grec : Tree → ModSt → Tree → ModSt) (s3 : ModSt) (sortForms : List Tree)
    (use : Tree) : ModSt :=
  if (GebBoot.«Modules.pxGeneric» (GebBoot.«Modules.stPx» s3)).label ≠ 0 then
    grec (Const.node (leaf 0) []) (GebBoot.«Modules.withOut» s3
      (GebBoot.«Prelude.append» (GebBoot.«Prelude.reverse» sortForms) (GebBoot.«Modules.stOut» s3)))
      use
  else
    let g := grec (Const.node (leaf 0) []) (GebBoot.«Modules.mkSt» (GebBoot.«Modules.stVis» s3) []
      (GebBoot.«Modules.stReg» s3) (GebBoot.«Modules.stEx» s3) (GebBoot.«Modules.stMem» s3)
      (GebBoot.«Modules.stMods» s3) (GebBoot.«Modules.pxMk»
        (GebBoot.«Modules.pxPolys» (GebBoot.«Modules.stPx» s3))
        (GebBoot.«Modules.pxInsts» (GebBoot.«Modules.stPx» s3))
        (GebBoot.«Modules.pxAbbrs» (GebBoot.«Modules.stPx» s3)) (leaf 1)
        (GebBoot.«Modules.pxFound» (GebBoot.«Modules.stPx» s3)))) use
    if g.1.label ≠ 0 then
      GebBoot.«Modules.withOut» s3 (GebBoot.«Modules.mkList» (GebBoot.«Modules.aGeneric» ::
        GebBoot.«Prelude.append» sortForms (GebBoot.«Prelude.reverse» (GebBoot.«Modules.stOut» g)))
          :: GebBoot.«Modules.stOut» s3)
    else GebBoot.«Modules.stFail»

/-- A state written in Geb with its trie of the names declared with type parameters replaced. -/
def gebPolyState (s2 : ModSt) (polys : Tree) : ModSt :=
  GebBoot.«Modules.mkSt» (GebBoot.«Modules.stVis» s2) (GebBoot.«Modules.stOut» s2)
    (GebBoot.«Modules.stReg» s2) (GebBoot.«Modules.stEx» s2) (GebBoot.«Modules.stMem» s2)
    (GebBoot.«Modules.stMods» s2) (GebBoot.«Modules.pxMk» polys
      (GebBoot.«Modules.pxInsts» (GebBoot.«Modules.stPx» s2))
      (GebBoot.«Modules.pxAbbrs» (GebBoot.«Modules.stPx» s2))
      (GebBoot.«Modules.pxGeneric» (GebBoot.«Modules.stPx» s2))
      (GebBoot.«Modules.pxFound» (GebBoot.«Modules.stPx» s2)))

/-- The elaboration of a declaration with type parameters written in Geb, once its names are
declared, is its entry and its constructors' recorded, then {lit}`gebPolyTail`. -/
theorem gebPolyDecl_eq (grec : Tree → ModSt → Tree → ModSt) (pre : Tree) (s2 : ModSt)
    (kw fl : Tree) (params rest ctors : List Tree) (scope : Tree) :
    gebPolyDecl grec pre s2 kw fl params rest ctors scope =
      gebPolyTail grec (gebPolyState s2 (GebBoot.«Trie.put» fl
        (Const.node (leaf 1) (GebBoot.«Prelude.length» params :: fl ::
          Const.node (leaf 0) (GebBoot.«Modules.atomNames» params) :: kw ::
            Const.node (leaf 0) rest :: scope :: GebBoot.«Prelude.single» pre))
        (Const.foldr (fun c t ↦ GebBoot.«Trie.put» (GebBoot.«Modules.qualify» pre
            (GebBoot.«Reader.nameOf» (Const.child c (leaf 0))))
            (GebBoot.«Reader.node2» (leaf 0) (GebBoot.«Prelude.length» params) fl) t)
          (GebBoot.«Modules.pxPolys» (GebBoot.«Modules.stPx» s2)) ctors)))
        (Const.foldr (fun a acc ↦ GebBoot.«Modules.mkList»
          (GebBoot.«Modules.aSort» :: GebBoot.«Prelude.single» a) :: acc) []
          (GebBoot.«Modules.sortArgs» params))
        (Const.node (leaf 3) (fl :: GebBoot.«Modules.sortArgs» params)) := rfl

/-- A state written in Geb with its trie of the names declared with type parameters replaced
holds Lean's with those names and their declarations replaced. -/
theorem polyState_rel {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {s2 : ModSt} {st2 : ElabState}
    (h2 : StRel RR MR s2 st2) {polys : Tree} {P : Polys} {D : List (Ident × PolyDecl)}
    (hP : PolyRel polys P) (hD : DeclRel polys D) :
    StRel RR MR (gebPolyState s2 polys) { st2 with polys := P, decls := D } := by
  refine ⟨rfl, h2.vis, h2.out, h2.reg, h2.ex, h2.mem, h2.mods, ?_, ?_, ?_, ?_, ?_, ?_, h2.px.bare⟩
  · change PolyRel (Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 0)) _
    rw [child_pxMk]
    exact hP
  · change DeclRel (Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 0)) _
    rw [child_pxMk]
    exact hD
  · intro i
    change GebBoot.«Prelude.isSome» (GebBoot.«Trie.find» (nameTree i)
      (Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 1))) = _
    rw [child_pxMk]
    exact h2.px.insts i
  · change AbbrRel (Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 2)) _
    rw [child_pxMk]
    exact h2.px.abbrs
  · change Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 3) = _
    rw [child_pxMk]
    exact h2.px.generic
  · change Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 4) = _
    rw [child_pxMk]
    exact h2.px.found

/-- A state written in Geb with no forms emitted, elaborated at opaque arguments, holds Lean's. -/
theorem genericStart_rel {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {s3 : ModSt} {st3 : ElabState}
    (h3 : StRel RR MR s3 st3) :
    StRel RR MR (GebBoot.«Modules.mkSt» (GebBoot.«Modules.stVis» s3) []
      (GebBoot.«Modules.stReg» s3) (GebBoot.«Modules.stEx» s3) (GebBoot.«Modules.stMem» s3)
      (GebBoot.«Modules.stMods» s3) (GebBoot.«Modules.pxMk»
        (GebBoot.«Modules.pxPolys» (GebBoot.«Modules.stPx» s3))
        (GebBoot.«Modules.pxInsts» (GebBoot.«Modules.stPx» s3))
        (GebBoot.«Modules.pxAbbrs» (GebBoot.«Modules.stPx» s3)) (leaf 1)
        (GebBoot.«Modules.pxFound» (GebBoot.«Modules.stPx» s3))))
      { st3 with out := [], generic := true } := by
  refine ⟨rfl, h3.vis, rfl, h3.reg, h3.ex, h3.mem, h3.mods, ?_, ?_, ?_, ?_, ?_, ?_, h3.px.bare⟩
  · change PolyRel (Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 0)) _
    rw [child_pxMk]
    exact h3.px.polys
  · change DeclRel (Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 0)) _
    rw [child_pxMk]
    exact h3.px.decls
  · intro i
    change GebBoot.«Prelude.isSome» (GebBoot.«Trie.find» (nameTree i)
      (Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 1))) = _
    rw [child_pxMk]
    exact h3.px.insts i
  · change AbbrRel (Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 2)) _
    rw [child_pxMk]
    exact h3.px.abbrs
  · change Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 3) = _
    rw [child_pxMk]
    rfl
  · change Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 4) = _
    rw [child_pxMk]
    exact h3.px.found

/-- The instance at opaque arguments of a declaration with type parameters written in Geb
mirrors Lean's, given an elaboration of its use that mirrors Lean's and keeps the names declared
with type parameters and their declarations. -/
theorem polyTail_mirrors {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} (grec : Tree → ModSt → Tree → ModSt) (lrec : ElabK)
    {s3 : ModSt} {st3 : ElabState} (h3 : StRel RR MR s3 st3) (fl : Ident) (sorts : List SExp)
    (huse : ∀ s' st', StRel RR MR s' st' → st'.polys = st3.polys → st'.decls = st3.decls →
      Mirrors (fun s a ↦ StRel RR MR s a ∧ a.polys = st3.polys ∧ a.decls = st3.decls)
        (grec (Const.node (leaf 0) []) s' (useTree (RoseTree.node (some fl) sorts)))
        (lrec [] st' (RoseTree.node (some fl) sorts))) :
    Mirrors (fun s a ↦ StRel RR MR s a ∧ a.polys = st3.polys ∧ a.decls = st3.decls)
      (gebPolyTail grec s3 ((sorts.map sortForm).map sexpTree)
        (useTree (RoseTree.node (some fl) sorts)))
      (leanPolyTail lrec st3 fl sorts) := by
  unfold gebPolyTail leanPolyTail
  rw [h3.px.generic]
  cases hg : st3.generic
  · simp only [ofBool, Bool.false_eq_true, ↓reduceIte, label_leaf, ne_eq, not_true_eq_false]
    refine mirrors_bind (fun g ↦ if g.1.label ≠ 0 then
        GebBoot.«Modules.withOut» s3 (GebBoot.«Modules.mkList» (GebBoot.«Modules.aGeneric» ::
          GebBoot.«Prelude.append» ((sorts.map sortForm).map sexpTree)
            (GebBoot.«Prelude.reverse» (GebBoot.«Modules.stOut» g))) :: GebBoot.«Modules.stOut» s3)
      else GebBoot.«Modules.stFail»)
      (huse _ _ (genericStart_rel h3) rfl rfl) (fun g a _ hok ⟨hga, _, _⟩ ↦ ?_) (fun g hf ↦ ?_)
    · rw [hok, label_leaf]
      simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte]
      refine ⟨rfl, ?_, rfl, rfl⟩
      have e : GebBoot.«Modules.mkList» (GebBoot.«Modules.aGeneric» ::
          GebBoot.«Prelude.append» ((sorts.map sortForm).map sexpTree)
            (GebBoot.«Prelude.reverse» (GebBoot.«Modules.stOut» g))) :: GebBoot.«Modules.stOut» s3 =
          (((st3.out ++ [slist (atom ['%', 'g', 'e', 'n', 'e', 'r', 'i', 'c'] ::
            sorts.map sortForm ++ a.out)]).map sexpTree).reverse) := by
        rw [hga.out, h3.out, append_eq, reverse_eq, List.reverse_reverse, List.map_append,
          List.reverse_append, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.singleton_append, ← mkList_sexpTree, List.cons_append,
          List.map_cons, List.map_append]
        rfl
      rw [e]
      exact withOut_rel (st' := { st3 with out := _, generic := false, users := a.users }) h3 rfl
        rfl rfl rfl rfl rfl rfl rfl rfl hg.symm rfl
    · rw [hf, label_leaf]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      rfl
  · simp only [ofBool, ↓reduceIte, label_leaf, ne_eq, one_ne_zero, not_false_eq_true]
    have e : GebBoot.«Prelude.append»
        (GebBoot.«Prelude.reverse» ((sorts.map sortForm).map sexpTree))
        (GebBoot.«Modules.stOut» s3) = ((st3.out ++ sorts.map sortForm).map sexpTree).reverse := by
      rw [h3.out, append_eq, reverse_eq, List.map_append, List.reverse_append]
    rw [e]
    exact huse _ _
      (withOut_rel (st' := { st3 with out := _, generic := true }) h3 rfl rfl rfl rfl rfl rfl rfl
        rfl rfl hg.symm rfl) rfl rfl

/-- No constructor's qualified name other than the declaration's is declared with type
parameters, where no constructor takes another declaration's name. -/
theorem lookup_of_ctorClash {D : List (Ident × PolyDecl)} {pre fl : Ident}
    {ctors : List (Ident × List SExp)} (h : ctorClash D pre fl ctors = false) :
    ∀ q ∈ ctors.map (fun c ↦ qualify pre c.1), q ≠ fl → D.lookup q = none := by
  intro q hq hne
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
  have hn := List.any_eq_false.mp h c hc
  rw [show (qualify pre c.1 != fl) = true from bne_iff_ne.mpr hne, Bool.true_and,
    Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hn
  exact hn

/-- The entry of a declaration with type parameters written in Geb holds Lean's. -/
theorem declEntry_mk (pre : Ident) (kw : SExp) (fl : Ident) (params : List Ident)
    (rest : List SExp) {sc : Tree} {scope : Visible} (hsc : VisRel sc scope) :
    DeclEntry (Const.node (leaf 1) (leaf params.length :: nameTree fl ::
        Const.node (leaf 0) (GebBoot.«Modules.atomNames» (params.map fun p ↦ sexpTree (atom p)))
          :: sexpTree kw :: Const.node (leaf 0) (rest.map sexpTree) :: sc ::
            GebBoot.«Prelude.single» (nameTree pre)))
      fl ⟨params, kw, rest, scope, pre⟩ := by
  have hc : ∀ i, Const.child (Const.node (leaf 1) (leaf params.length :: nameTree fl ::
        Const.node (leaf 0) (GebBoot.«Modules.atomNames» (params.map fun p ↦ sexpTree (atom p)))
          :: sexpTree kw :: Const.node (leaf 0) (rest.map sexpTree) :: sc ::
            GebBoot.«Prelude.single» (nameTree pre))) (leaf i) =
      [leaf params.length, nameTree fl,
        Const.node (leaf 0) (GebBoot.«Modules.atomNames» (params.map fun p ↦ sexpTree (atom p))),
        sexpTree kw, Const.node (leaf 0) (rest.map sexpTree), sc, nameTree pre].getD i (leaf 0) :=
    fun i ↦ by rw [child_eq]; rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hc] <;> simp only [List.getD_cons_succ,
    List.getD_cons_zero]
  · refine (children_mk 0 _).trans ?_
    rw [show (params.map fun p ↦ sexpTree (atom p)) = (params.map atom).map sexpTree by
      rw [List.map_map]; rfl, atomNames_eq, List.filterMap_map]
    congr 1
    exact List.filterMap_some
  · exact children_mk 0 _
  · exact hsc

/-- The elaboration of a declaration with type parameters written in Geb, once its names are
declared and no constructor takes another declaration's name, mirrors Lean's, given an
elaboration of its use at opaque arguments that mirrors Lean's and keeps the names declared
with type parameters and their declarations. -/
theorem polyBody_mirrors {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} (grec : Tree → ModSt → Tree → ModSt) (lrec : ElabK)
    {s2 : ModSt} {st2 : ElabState} (h2 : StRel RR MR s2 st2) (pre : Ident) (kw : SExp)
    (fl : Ident) (params : List Ident) (rest : List SExp) (ctors : List (Ident × List SExp))
    {sc : Tree} {scope : Visible} (hsc : VisRel sc scope)
    (hclash : ctorClash st2.decls pre fl ctors = false)
    (huse : ∀ s' st', StRel RR MR s' st' →
      st'.polys = (fl, ⟨params.length, fl⟩) :: ctorRefs pre ⟨params.length, fl⟩ ctors ++
        st2.polys →
      st'.decls = (fl, ⟨params, kw, rest, scope, pre⟩) :: st2.decls →
      Mirrors (fun s a ↦ StRel RR MR s a ∧
          a.polys = (fl, ⟨params.length, fl⟩) :: ctorRefs pre ⟨params.length, fl⟩ ctors ++
            st2.polys ∧
          a.decls = (fl, ⟨params, kw, rest, scope, pre⟩) :: st2.decls)
        (grec (Const.node (leaf 0) []) s'
          (useTree (RoseTree.node (some fl) ((List.range params.length).map sortArg))))
        (lrec [] st' (RoseTree.node (some fl) ((List.range params.length).map sortArg)))) :
    Mirrors (fun s a ↦ StRel RR MR s a ∧
        a.polys = (fl, ⟨params.length, fl⟩) :: ctorRefs pre ⟨params.length, fl⟩ ctors ++
          st2.polys ∧
        a.decls = (fl, ⟨params, kw, rest, scope, pre⟩) :: st2.decls)
      (gebPolyDecl grec (nameTree pre) s2 (sexpTree kw) (nameTree fl)
        (params.map fun p ↦ sexpTree (atom p)) (rest.map sexpTree)
        ((ctors.map ctorSExp).map sexpTree) sc)
      (leanPolyBody lrec pre st2 kw fl params rest ctors scope) := by
  rw [gebPolyDecl_eq, ctorPuts_eq, sortArgs_eq, sortForms_eq, SerializeMirror.length_eq,
    List.length_map]
  have hu : Const.node (leaf 3) (nameTree fl ::
      ((List.range params.length).map sortArg).map sexpTree) =
      useTree (RoseTree.node (some fl) ((List.range params.length).map sortArg)) := by
    rw [useTree_node]
    rfl
  have hR : ctorRefs pre ⟨params.length, fl⟩ ctors =
      (ctors.map fun c ↦ qualify pre c.1).map (·, ⟨params.length, fl⟩) := by
    rw [ctorRefs, List.map_map]
    rfl
  rw [hu]
  have hE := declEntry_mk pre kw fl params rest hsc
  have hP := polyRel_declPuts h2.px.polys fl _ params.length hE.arity hE.name
    (ctors.map fun c ↦ qualify pre c.1)
  have hD := declRel_declPuts h2.px.decls fl _ params.length _ hE _
    (lookup_of_ctorClash hclash)
  rw [← hR] at hP
  exact polyTail_mirrors grec lrec (polyState_rel h2 hP hD) fl _ huse

/-! ## Declarations with type parameters -/

/-- The names of atoms read as type parameters are the atoms' names. -/
theorem mapM_need_atoms (names : List Ident) (m : String) :
    (names.map atom).mapM (fun p ↦ need p.label m) = (pure names : Elab (List Ident)) := by
  refine List.rec rfl (fun x xs ih ↦ ?_) names
  rw [List.map_cons, List.mapM_cons, ih]
  rfl

/-- The elaboration of a declaration whose name is a name over type parameters that are names,
by {name}`Geb.Kernel.elabDecl`. -/
theorem elabDecl_poly (rec : ElabK) (pre : Ident) (st : ElabState) (kw : SExp) (n : Ident)
    (names : List Ident) (rest : List SExp) :
    elabDecl rec pre st (slist (kw :: slist (atom n :: names.map atom) :: rest)) = (do
      unless formsOf kw rest == some rest.length do throw otherForm
      unless isKw kw "def" || isKw kw "defn" || isKw kw "data" do
        throw "only a def, a defn and a data take type parameters"
      if names.isEmpty then throw s!"{String.ofList n} names no type parameter"
      let st1 ← declare st n (qualify pre n)
      let ctors ← if isKw kw "data" then ctorsOf rest else pure []
      let st2 ← declareAll st1 (ctors.map fun (c, _) ↦ (c, qualify pre c))
      if ctorClash st2.decls pre (qualify pre n) ctors then
        throw s!"a constructor of {String.ofList (qualify pre n)} takes the name of a \
          declaration with type parameters"
      leanPolyBody rec pre st2 kw (qualify pre n) names rest ctors
        (if isKw kw "data" then st1.vis else st.vis)) := by
  unfold elabDecl formsOf slist atom
  simp only [RoseTree.children_node, RoseTree.label_node]
  rw [show (names.map fun s ↦ RoseTree.node (some s) []) = names.map atom from rfl,
    mapM_need_atoms]
  rfl

/-- The elaboration of a declaration with type parameters written in Geb, once its forms are as
many as its keyword takes and its type parameters are names of a definition, a function or a
datatype: its name and its constructors' declared, and, unless a constructor takes another
declaration's name, {lit}`gebPolyDecl`. -/
def gebPolyStart (grec : Tree → ModSt → Tree → ModSt) (pre : Ident) (s : ModSt) (kw : SExp)
    (n : Ident) (names : List Ident) (rest : List SExp) (isData : Bool) : ModSt :=
  let fl := GebBoot.«Modules.qualify» (nameTree pre) (nameTree n)
  let s1 := GebBoot.«Modules.declare» s (nameTree n) fl
  let ctors := if isData then rest.map sexpTree else []
  let s2 := GebBoot.«Modules.declareAll» s1 (Const.foldr (fun c acc ↦
    GebBoot.«Reader.node2» (leaf 0) (GebBoot.«Reader.nameOf» (Const.child c (leaf 0)))
      (GebBoot.«Modules.qualify» (nameTree pre) (GebBoot.«Reader.nameOf» (Const.child c (leaf 0))))
        :: acc) [] ctors)
  if s2.1.label = 0 then GebBoot.«Modules.stFail»
  else if (GebBoot.«Modules.ctorClash» (GebBoot.«Modules.stPolys» s2) (nameTree pre) fl
      ctors).label ≠ 0 then GebBoot.«Modules.stFail»
  else gebPolyDecl grec (nameTree pre) s2 (sexpTree kw) fl (names.map fun p ↦ sexpTree (atom p))
    (rest.map sexpTree) ctors
    (if isData then GebBoot.«Modules.stVis» s1 else GebBoot.«Modules.stVis» s)

/-- The elaboration of a declaration whose name is a name over type parameters that are names,
written in Geb: a failure unless its forms are as many as its keyword takes and its keyword
takes type parameters, and otherwise {lit}`gebPolyStart`. -/
theorem gebElabDecl_poly (grec : Tree → ModSt → Tree → ModSt) (pre : Ident) (s : ModSt)
    (hs : s.1 = leaf 1) (kw : SExp) (n : Ident) (names : List Ident) (rest : List SExp) :
    gebElabDecl grec (nameTree pre) s
        (sexpTree (slist (kw :: slist (atom n :: names.map atom) :: rest))) =
      if (GebBoot.«Prelude.and» (gebForms (sexpTree kw) (leaf (rest.length + 2))
          (rest.map sexpTree)) (gebTyped (sexpTree kw) (leaf 1)
            (names.map fun p ↦ sexpTree (atom p)))).label = 0 then
        GebBoot.«Modules.stFail»
      else gebPolyStart grec pre s kw n names rest (isKw kw "data") := by
  unfold gebElabDecl gebPolyStart
  simp only [children_slist, arity_slist, List.map_cons, at_eq, List.getD_cons_zero,
    List.getD_cons_succ, drop_eq, List.drop_succ_cons, List.drop_zero, isList_sexpTree,
    label_atom, ↓reduceIte, isAtom_sexpTree, nameOf_atom, hs, label_leaf, Option.isSome_some,
    FreeTopos.Agreement.Base.lt_leaf, List.length_cons, ne_eq, Nat.succ_ne_zero,
    not_false_eq_true, ofBool, kwData_eq, named_eq,
    decide_eq_true (show 1 < rest.length + 1 + 1 by omega), label_slist, Option.isNone_none,
    nonEmpty_eq, List.isEmpty_cons, Bool.not_false, child_sexpTree_slist, List.map_map]
  rw [show rest.length + 1 + 1 = rest.length + 2 from rfl,
    show (sexpTree ∘ atom) = fun p ↦ sexpTree (atom p) from rfl]
  cases isKw kw "data" <;> split_ifs <;> simp_all

/-- The elaborations of a declaration's use at opaque arguments mirror each other and keep the
names declared with type parameters and their declarations, from states holding the names and
declarations given. -/
def UsesAt (RR : Tree → List (Ident × ModDef) → Prop) (MR : List Tree → List ModNode → Prop)
    (grec : Tree → ModSt → Tree → ModSt) (lrec : ElabK) (P : Polys)
    (D : List (Ident × PolyDecl)) (fl : Ident) (k : ℕ) : Prop :=
  ∀ s' st', StRel RR MR s' st' → st'.polys = P → st'.decls = D →
    Mirrors (fun s a ↦ StRel RR MR s a ∧ a.polys = P ∧ a.decls = D)
      (grec (Const.node (leaf 0) []) s'
        (useTree (RoseTree.node (some fl) ((List.range k).map sortArg))))
      (lrec [] st' (RoseTree.node (some fl) ((List.range k).map sortArg)))

/-- A state holds the names declared with type parameters and the declarations of another, with
a declaration's name over type parameters before them and its constructors', none of which takes
the name of another declaration with type parameters. -/
def PolyExt (st : ElabState) (pre n : Ident) (names : List Ident) (kw : SExp)
    (rest : List SExp) (a : ElabState) : Prop :=
  ∃ ctors scope, ctorClash st.decls pre (qualify pre n) ctors = false ∧
    a.polys = (qualify pre n, ⟨names.length, qualify pre n⟩) ::
      ctorRefs pre ⟨names.length, qualify pre n⟩ ctors ++ st.polys ∧
    a.decls = (qualify pre n, ⟨names, kw, rest, scope, pre⟩) :: st.decls

/-- The elaboration of a declaration with type parameters written in Geb, once its forms are as
many as its keyword takes and its type parameters are names of a definition, a function or a
datatype, mirrors Lean's, where the constructors of a datatype are read and the elaborations of
the declaration's use at opaque arguments mirror each other. -/
theorem polyStart_mirrors {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} (grec : Tree → ModSt → Tree → ModSt) (lrec : ElabK)
    {s : ModSt} {st : ElabState} (hc : StRel RR MR s st) (pre : Ident) (kw : SExp) (n : Ident)
    (names : List Ident) (rest : List SExp) (isData : Bool)
    (hdata : isData = true → ∃ cs, ctorsOf rest = .ok cs ∧ rest = cs.map ctorSExp)
    (huse : ∀ ctors scope, ctorClash st.decls pre (qualify pre n) ctors = false →
      UsesAt RR MR grec lrec
        ((qualify pre n, ⟨names.length, qualify pre n⟩) ::
          ctorRefs pre ⟨names.length, qualify pre n⟩ ctors ++ st.polys)
        ((qualify pre n, ⟨names, kw, rest, scope, pre⟩) :: st.decls) (qualify pre n)
        names.length) :
    Mirrors (fun s a ↦ StRel RR MR s a ∧ PolyExt st pre n names kw rest a)
      (gebPolyStart grec pre s kw n names rest isData) (do
      let st1 ← declare st n (qualify pre n)
      let ctors ← if isData then ctorsOf rest else pure []
      let st2 ← declareAll st1 (ctors.map fun (c, _) ↦ (c, qualify pre c))
      if ctorClash st2.decls pre (qualify pre n) ctors then
        throw s!"a constructor of {String.ofList (qualify pre n)} takes the name of a \
          declaration with type parameters"
      leanPolyBody lrec pre st2 kw (qualify pre n) names rest ctors
        (if isData then st1.vis else st.vis)) := by
  unfold gebPolyStart
  dsimp only
  rw [qualify_eq]
  have h1 := declare_mirrors hc n (qualify pre n)
  generalize GebBoot.«Modules.declare» s (nameTree n) (nameTree (qualify pre n)) = s1 at h1 ⊢
  cases hd : declare st n (qualify pre n) with
  | error e =>
    rw [hd] at h1
    rw [declareAll_fail s1 h1, h1]
    exact rfl
  | ok st1 =>
    rw [hd] at h1
    obtain ⟨h1ok, h1r⟩ := h1
    obtain ⟨hp1, hd1, _⟩ := declare_keeps hd
    cases isData
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show GebBoot.«Modules.declareAll» s1 (Const.foldr (fun c acc ↦
        GebBoot.«Reader.node2» (leaf 0) (GebBoot.«Reader.nameOf» (Const.child c (leaf 0)))
          (GebBoot.«Modules.qualify» (nameTree pre)
            (GebBoot.«Reader.nameOf» (Const.child c (leaf 0)))) :: acc) [] []) = s1 from rfl,
        h1ok, label_leaf]
      simp only [one_ne_zero, ↓reduceIte]
      change Mirrors _ (if (GebBoot.«Modules.ctorClash» _ _ _ []).label ≠ 0 then _ else _) _
      rw [show ∀ a b c, GebBoot.«Modules.ctorClash» a b c [] = leaf 0 from fun _ _ _ ↦ rfl]
      simp only [label_leaf, ne_eq, not_true_eq_false, ↓reduceIte]
      have hu := huse [] st.vis rfl
      rw [← hp1, ← hd1] at hu
      refine mirrors_mono (fun _ _ ⟨h, hp, hd⟩ ↦ ⟨h, [], st.vis, rfl, ?_, ?_⟩)
        (polyBody_mirrors grec lrec h1r pre kw (qualify pre n) names rest [] hc.vis rfl hu)
      · rw [hp, hp1]
      · rw [hd, hd1]
    · obtain ⟨cs, hcs, rfl⟩ := hdata rfl
      simp only [↓reduceIte]
      rw [ctorPairs_eq, hcs]
      change Mirrors _ _ (declareAll st1 (cs.map fun (c, _) ↦ (c, qualify pre c)) >>= fun st2 ↦
        if ctorClash st2.decls pre (qualify pre n) cs then
          throw s!"a constructor of {String.ofList (qualify pre n)} takes the name of a \
            declaration with type parameters"
        else leanPolyBody lrec pre st2 kw (qualify pre n) names (cs.map ctorSExp) cs st1.vis)
      have h2 := declareAll_mirrors (cs.map fun (c, _) ↦ (c, qualify pre c)) h1r
      generalize GebBoot.«Modules.declareAll» s1 _ = s2 at h2 ⊢
      cases hd2 : declareAll st1 (cs.map fun (c, _) ↦ (c, qualify pre c)) with
      | error e =>
        rw [hd2] at h2
        rw [h2, label_leaf]
        rfl
      | ok st2 =>
        rw [hd2] at h2
        obtain ⟨h2ok, h2r⟩ := h2
        obtain ⟨hp2, hd2', _⟩ := declareAll_keeps _ hd2
        rw [h2ok, label_leaf]
        simp only [one_ne_zero, ↓reduceIte]
        rw [show GebBoot.«Modules.stPolys» s2 =
            GebBoot.«Modules.pxPolys» (GebBoot.«Modules.stPx» s2) from rfl,
          ctorClash_eq h2r.px.decls, ok_bind]
        cases hcl : ctorClash st2.decls pre (qualify pre n) cs
        · simp only [ofBool, Bool.false_eq_true, ↓reduceIte, label_leaf, ne_eq,
            not_true_eq_false]
          have hcl' : ctorClash st.decls pre (qualify pre n) cs = false := by
            rw [← hd1, ← hd2']
            exact hcl
          have hu := huse cs st1.vis hcl'
          rw [← hp1, ← hd1, ← hp2, ← hd2'] at hu
          refine mirrors_mono (fun _ _ ⟨h, hp, hd⟩ ↦ ⟨h, cs, st1.vis, hcl', ?_, ?_⟩)
            (polyBody_mirrors grec lrec h2r pre kw (qualify pre n) names _ cs h1r.vis hcl hu)
          · rw [hp, hp2, hp1]
          · rw [hd, hd2', hd1]
        · simp only [ofBool, ↓reduceIte, label_leaf, ne_eq, one_ne_zero, not_false_eq_true]
          rfl

/-- Type parameters that are names are atoms, written in Geb. -/
theorem foldr_isAtom (names : List Ident) :
    Const.foldr (fun p r ↦ GebBoot.«Prelude.and» (GebBoot.«Reader.isAtom» p) r) (leaf 1)
      (names.map fun p ↦ sexpTree (atom p)) = ofBool true := by
  rw [Const.foldr]
  refine List.rec rfl (fun x xs ih ↦ ?_) names
  rw [List.map_cons, List.foldr_cons, ih, isAtom_sexpTree, label_atom, Option.isSome_some]
  rfl

/-- The elaboration of a declaration whose name is a name over type parameters that are names,
by {name}`Geb.Kernel.elabDecl`: a failure unless its forms are as many as its keyword takes, its
keyword takes type parameters and it has some, and otherwise its names declared and its entry
recorded. -/
theorem elabDecl_polyGuard (rec : ElabK) (pre : Ident) (st : ElabState) (kw : SExp) (n : Ident)
    (names : List Ident) (rest : List SExp) :
    ∃ e, elabDecl rec pre st (slist (kw :: slist (atom n :: names.map atom) :: rest)) =
      if ((formsOf kw rest == some rest.length) &&
          (isKw kw "def" || isKw kw "defn" || isKw kw "data") && !names.isEmpty) = true then (do
        let st1 ← declare st n (qualify pre n)
        let ctors ← if isKw kw "data" then ctorsOf rest else pure []
        let st2 ← declareAll st1 (ctors.map fun (c, _) ↦ (c, qualify pre c))
        if ctorClash st2.decls pre (qualify pre n) ctors then
          throw s!"a constructor of {String.ofList (qualify pre n)} takes the name of a \
            declaration with type parameters"
        leanPolyBody rec pre st2 kw (qualify pre n) names rest ctors
          (if isKw kw "data" then st1.vis else st.vis))
      else .error e := by
  rw [elabDecl_poly]
  cases (formsOf kw rest == some rest.length) <;>
    cases (isKw kw "def" || isKw kw "defn" || isKw kw "data") <;> cases names.isEmpty <;>
    exact ⟨_, rfl⟩

/-- The elaboration of a declaration whose name is a name over type parameters that are names
written in Geb mirrors {name}`Geb.Kernel.elabDecl`, given elaborations of the declaration's use
at opaque arguments that mirror each other where it has type parameters. -/
theorem elabDeclNames_mirrors {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} (grec : Tree → ModSt → Tree → ModSt) (lrec : ElabK)
    {s : ModSt} {st : ElabState} (hc : StRel RR MR s st) (pre : Ident) (kw : SExp)
    (n : Ident) (names : List Ident) (rest : List SExp) (hrest : ∀ c ∈ rest, Plain c)
    (huse : names ≠ [] → ∀ ctors scope, ctorClash st.decls pre (qualify pre n) ctors = false →
      UsesAt RR MR grec lrec
        ((qualify pre n, ⟨names.length, qualify pre n⟩) ::
          ctorRefs pre ⟨names.length, qualify pre n⟩ ctors ++ st.polys)
        ((qualify pre n, ⟨names, kw, rest, scope, pre⟩) :: st.decls) (qualify pre n)
        names.length) :
    Mirrors (fun s a ↦ StRel RR MR s a ∧ PolyExt st pre n names kw rest a)
      (GebBoot.«Modules.elabDecl» grec (nameTree pre) s
        (sexpTree (slist (kw :: slist (atom n :: names.map atom) :: rest))))
      (elabDecl lrec pre st (slist (kw :: slist (atom n :: names.map atom) :: rest))) := by
  obtain ⟨e, he⟩ := elabDecl_polyGuard lrec pre st kw n names rest
  rw [he, elabDecl_geb, gebElabDecl_poly grec pre s hc.ok]
  unfold gebForms gebTyped formsOf
  simp only [kwDef_eq, kwDeftype_eq, kwDefnum_eq, kwDefn_eq, kwData_eq, named_eq, or_ofBool,
    ite_ofBool, eq_ofBool, ← Bool.or_assoc, foldr_isAtom, nonEmpty_eq, and_ofBool,
    List.isEmpty_map, Bool.and_true, label_leaf, one_ne_zero, ne_eq, not_false_eq_true,
    ↓reduceIte]
  have hstart := polyStart_mirrors grec lrec hc pre kw n names rest
  cases hD : isKw kw "data"
  · have hF : (if (isKw kw "def" || isKw kw "deftype" || isKw kw "defnum") = true then
          ofBool (rest.length + 2 == 3)
        else if isKw kw "defn" = true then ofBool (rest.length + 2 == 5) else leaf 0) =
        ofBool ((if (isKw kw "def" || isKw kw "deftype" || isKw kw "defnum") = true then some 1
          else if isKw kw "defn" = true then some 3 else none) == some rest.length) := by
      cases (isKw kw "def" || isKw kw "deftype" || isKw kw "defnum") <;>
        cases isKw kw "defn" <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rfl
      · congr 1
        by_cases hL : rest.length = 3
        · rw [hL]
          rfl
        · rw [beq_false_of_ne (show rest.length + 2 ≠ 5 by omega),
            beq_false_of_ne fun h ↦ hL (Option.some_inj.mp h).symm]
      all_goals
        congr 1
        by_cases hL : rest.length = 1
        · rw [hL]
          rfl
        · rw [beq_false_of_ne (show rest.length + 2 ≠ 3 by omega),
            beq_false_of_ne fun h ↦ hL (Option.some_inj.mp h).symm]
    simp only [Bool.false_eq_true, ↓reduceIte] at hF ⊢
    rw [hF, and_ofBool, ← Bool.and_assoc, label_ofBool]
    cases hb : (_ && _ && _ : Bool)
    · rfl
    · refine hstart false (fun h ↦ by cases h) (huse fun h ↦ ?_)
      subst h
      simp only [List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_eq_true] at hb
  · obtain ⟨hG, hN⟩ := isKw_data hD
    rw [hG, hN]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_true, Bool.true_and, beq_self_eq_true]
    rcases ctors_cases rest hrest with ⟨cs, hcs, hr, hk⟩ | ⟨⟨e', he'⟩, hk⟩
    · rw [hk]
      cases hb : names.isEmpty
      · refine hstart true (fun _ ↦ ⟨cs, hcs, hr⟩) (huse fun h ↦ ?_)
        subst h
        exact Bool.noConfusion hb
      · rfl
    · rw [hk]
      cases names.isEmpty
      · simp only [GebBoot.«Prelude.and», label_leaf, ↓reduceIte, Bool.not_false]
        rw [he']
        cases declare st n (qualify pre n) <;> rfl
      · rfl

/-! ## Declarations whose name is not a name over names -/

theorem foldr_isAtom_eq (ps : List SExp) :
    Const.foldr (fun p r ↦ GebBoot.«Prelude.and» (GebBoot.«Reader.isAtom» p) r) (leaf 1)
      (ps.map sexpTree) = ofBool (ps.all fun p ↦ p.label.isSome) := by
  rw [Const.foldr]
  refine List.rec rfl (fun x xs ih ↦ ?_) ps
  rw [List.map_cons, List.foldr_cons, ih, isAtom_sexpTree, and_ofBool, List.all_cons]

/-- A declaration whose name is a list that is not a name over names fails, written in Geb. -/
theorem gebElabDecl_list (grec : Tree → ModSt → Tree → ModSt) (pre : Ident) (s : ModSt)
    (hs : s.1 = leaf 1) (kw : SExp) (h : SExp) (ps rest : List SExp)
    (hn : (h.label.isSome && ps.all fun p ↦ p.label.isSome) = false) :
    gebElabDecl grec (nameTree pre) s (sexpTree (slist (kw :: slist (h :: ps) :: rest))) =
      GebBoot.«Modules.stFail» := by
  unfold gebElabDecl
  dsimp only
  refine ite_eq_right_of_eq_false _ _ (eq_false fun hc ↦ hc ?_)
  unfold gebTyped
  simp only [children_slist, arity_slist, List.map_cons, at_eq, List.getD_cons_zero,
    List.getD_cons_succ, drop_eq, List.drop_succ_cons, List.drop_zero, isList_sexpTree,
    ↓reduceIte, isAtom_sexpTree, hs, label_leaf, FreeTopos.Agreement.Base.lt_leaf,
    List.length_cons, ne_eq, ofBool, label_slist, Option.isNone_none, nonEmpty_eq,
    List.isEmpty_cons, Bool.not_false, child_sexpTree_slist, foldr_isAtom_eq, one_ne_zero,
    not_false_eq_true, decide_eq_true (show 1 < rest.length + 1 + 1 by omega)]
  cases hh : h.label.isSome <;> simp only [hh, Bool.true_and, Bool.false_and] at hn <;>
    simp only [hn, Bool.false_eq_true, ↓reduceIte, label_leaf, not_true_eq_false,
      GebBoot.«Prelude.and», ite_self]

/-- A declaration whose name is the empty list fails, written in Geb. -/
theorem gebElabDecl_nil (grec : Tree → ModSt → Tree → ModSt) (pre : Ident) (s : ModSt)
    (hs : s.1 = leaf 1) (kw : SExp) (rest : List SExp) :
    gebElabDecl grec (nameTree pre) s (sexpTree (slist (kw :: slist [] :: rest))) =
      GebBoot.«Modules.stFail» := by
  unfold gebElabDecl
  dsimp only
  refine ite_eq_right_of_eq_false _ _ (eq_false fun hc ↦ hc ?_)
  simp only [children_slist, arity_slist, List.map_cons, at_eq, List.getD_cons_zero,
    List.getD_cons_succ, drop_eq, List.drop_succ_cons, List.drop_zero, isList_sexpTree,
    ↓reduceIte, hs, label_leaf, FreeTopos.Agreement.Base.lt_leaf,
    List.length_cons, ne_eq, ofBool, label_slist, Option.isNone_none, nonEmpty_eq,
    List.isEmpty_nil, List.map_nil, Bool.not_true, Bool.false_eq_true, one_ne_zero,
    not_false_eq_true, decide_eq_true (show 1 < rest.length + 1 + 1 by omega)]
  simp only [not_true_eq_false, ↓reduceIte, isAtom_sexpTree, label_slist, Option.isSome_none,
    ofBool, Bool.false_eq_true, label_leaf]

/-- A declaration without a name fails, written in Geb. -/
theorem gebElabDecl_short (grec : Tree → ModSt → Tree → ModSt) (pre : Ident) (s : ModSt)
    (kw : SExp) :
    gebElabDecl grec (nameTree pre) s (sexpTree (slist [kw])) = GebBoot.«Modules.stFail» := by
  unfold gebElabDecl
  dsimp only
  refine ite_eq_right_of_eq_false _ _ (eq_false fun hc ↦ hc ?_)
  simp only [arity_slist, List.length_cons, List.length_nil, FreeTopos.Agreement.Base.lt_leaf]
  rw [show decide (1 < 0 + 1) = false from rfl]
  simp only [ofBool, Bool.false_eq_true, ↓reduceIte, label_leaf, ne_eq, not_true_eq_false,
    ite_self]

/-- The type parameters of a declaration fail to be read once one is not a name. -/
theorem mapM_need_fail (ps : List SExp) (m : String)
    (h : (ps.all fun p ↦ p.label.isSome) = false) :
    ∃ e, ps.mapM (fun p ↦ need p.label m) = (.error e : Elab (List Ident)) := by
  refine List.rec (fun h ↦ by cases h) (fun p ps ih h ↦ ?_) ps h
  rw [List.mapM_cons]
  cases hp : p.label with
  | none => exact ⟨m, rfl⟩
  | some s =>
    rw [List.all_cons, hp, Option.isSome_some, Bool.true_and] at h
    obtain ⟨e, he⟩ := ih h
    rw [he]
    exact ⟨e, rfl⟩

/-- A declaration whose name is a list that is not a name over names fails. -/
theorem elabDecl_list (rec : ElabK) (pre : Ident) (st : ElabState) (kw h : SExp)
    (ps rest : List SExp) (hn : (h.label.isSome && ps.all fun p ↦ p.label.isSome) = false) :
    ∃ e, elabDecl rec pre st (slist (kw :: slist (h :: ps) :: rest)) = .error e := by
  cases hh : h.label with
  | none =>
    unfold elabDecl slist
    simp only [RoseTree.children_node, RoseTree.label_node, hh]
    exact ⟨otherForm, rfl⟩
  | some s =>
    rw [hh, Option.isSome_some, Bool.true_and] at hn
    obtain ⟨e, he⟩ := mapM_need_fail ps "a type parameter is not a name" hn
    unfold elabDecl slist
    simp only [RoseTree.children_node, RoseTree.label_node, hh, he]
    exact ⟨e, rfl⟩

/-- A declaration whose name is the empty list fails. -/
theorem elabDecl_nil (rec : ElabK) (pre : Ident) (st : ElabState) (kw : SExp)
    (rest : List SExp) : ∃ e, elabDecl rec pre st (slist (kw :: slist [] :: rest)) = .error e := by
  unfold elabDecl slist
  simp only [RoseTree.children_node, RoseTree.label_node]
  exact ⟨otherForm, rfl⟩

/-- A declaration without a name fails. -/
theorem elabDecl_short (rec : ElabK) (pre : Ident) (st : ElabState) (kw : SExp) :
    ∃ e, elabDecl rec pre st (slist [kw]) = .error e := by
  unfold elabDecl slist
  simp only [RoseTree.children_node]
  exact ⟨otherForm, rfl⟩

/-- A plain S-expression whose label is a name is that name. -/
theorem eq_atom_of_plain {x : SExp} {n : Ident} (hp : Plain x) (hx : x.label = some n) :
    x = atom n := by
  have hp' := (plain_node x.label x.children).mp (by rwa [RoseTree.node_label_children])
  rw [← RoseTree.node_label_children x, hx, hp'.1 n hx]
  rfl

/-- Plain S-expressions each of whose labels is a name are those names. -/
theorem eq_map_atom (ps : List SExp) (hp : ∀ p ∈ ps, Plain p)
    (h : (ps.all fun p ↦ p.label.isSome) = true) :
    ∃ names : List Ident, ps = names.map atom := by
  refine List.rec (fun _ _ ↦ ⟨[], rfl⟩) (fun p ps ih hp h ↦ ?_) ps hp h
  rw [List.all_cons, Bool.and_eq_true] at h
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h.1
  obtain ⟨names, hns⟩ := ih (fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)) h.2
  exact ⟨n :: names, by rw [List.map_cons, ← hns, eq_atom_of_plain (hp p List.mem_cons_self) hn]⟩

/-! ## The declarations with type parameters -/

/-- The declarations with type parameters hold forms as the reader writes them and type
parameters, and each name declared with type parameters denotes a declaration. -/
def DeclsOk (st : ElabState) : Prop :=
  DeclsPlain st ∧ (∀ q d, st.decls.lookup q = some d → d.params ≠ []) ∧
    ∀ q, Principal st.polys q → Declared st q

/-- {lit}`DeclsOk` holds of a state with the names declared with type parameters and the
declarations of one of which it holds. -/
theorem declsOk_congr {st st' : ElabState} (hp : st'.polys = st.polys)
    (hd : st'.decls = st.decls) (h : DeclsOk st) : DeclsOk st' := by
  unfold DeclsOk DeclsPlain Declared at *
  rw [hp, hd]
  exact h

/-- {lit}`DeclsOk` holds of a state with a declaration's name over type parameters and its
constructors' before the names and declarations of one of which it holds, where the declaration
has type parameters and holds forms as the reader writes them. -/
theorem declsOk_ext {st a : ElabState} {pre n : Ident} {names : List Ident} {kw : SExp}
    {rest : List SExp} (h : DeclsOk st) (hkw : Plain kw) (hrest : ∀ c ∈ rest, Plain c)
    (hn : names ≠ []) (he : PolyExt st pre n names kw rest a) : DeclsOk a := by
  obtain ⟨ctors, scope, hcl, hp, hd⟩ := he
  obtain ⟨hpl, hne, hdecl⟩ := h
  have hlk : ∀ q, a.decls.lookup q = if q = qualify pre n then
      some ⟨names, kw, rest, scope, pre⟩ else st.decls.lookup q := fun q ↦ by
    rw [hd, List.lookup_cons]
    by_cases hq : q = qualify pre n
    · simp only [hq, beq_self_eq_true, ↓reduceIte]
    · rw [beq_false_of_ne hq]
      simp only [hq, ↓reduceIte]
  have hpk : ∀ q, a.polys.lookup q = if q = qualify pre n then
      some ⟨names.length, qualify pre n⟩ else
      if q ∈ ctors.map (fun c ↦ qualify pre c.1) then some ⟨names.length, qualify pre n⟩
      else st.polys.lookup q := fun q ↦ by
    rw [hp, List.cons_append, List.lookup_cons,
      show ctorRefs pre ⟨names.length, qualify pre n⟩ ctors =
      (ctors.map fun c ↦ qualify pre c.1).map (·, ⟨names.length, qualify pre n⟩) by
        rw [ctorRefs, List.map_map]; rfl, lookup_map_append]
    by_cases hq : q = qualify pre n
    · simp only [hq, beq_self_eq_true, ↓reduceIte]
    · rw [beq_false_of_ne hq]
      simp only [hq, ↓reduceIte]
  have hfl : Declared a (qualify pre n) :=
    ⟨⟨names, kw, rest, scope, pre⟩, by rw [hlk]; simp only [↓reduceIte],
      by rw [hpk]; simp only [↓reduceIte, Option.map_some]⟩
  refine ⟨fun q d hq ↦ ?_, fun q d hq ↦ ?_, fun q ⟨m, ref, hm, hr⟩ ↦ ?_⟩
  · rw [hlk] at hq
    by_cases hqf : q = qualify pre n
    · simp only [hqf, ↓reduceIte, Option.some.injEq] at hq
      subst hq
      exact ⟨hkw, hrest⟩
    · simp only [hqf, ↓reduceIte] at hq
      exact hpl q d hq
  · rw [hlk] at hq
    by_cases hqf : q = qualify pre n
    · simp only [hqf, ↓reduceIte, Option.some.injEq] at hq
      subst hq
      exact hn
    · simp only [hqf, ↓reduceIte] at hq
      exact hne q d hq
  · subst hr
    rw [hpk] at hm
    by_cases hmf : m = qualify pre n
    · simp only [hmf, ↓reduceIte, Option.some.injEq] at hm
      subst hm
      exact hfl
    by_cases hmc : m ∈ ctors.map (fun c ↦ qualify pre c.1)
    · simp only [hmf, hmc, ↓reduceIte, Option.some.injEq] at hm
      subst hm
      exact hfl
    simp only [hmf, hmc, ↓reduceIte] at hm
    obtain ⟨d, hdl, hda⟩ := hdecl _ ⟨m, ref, hm, rfl⟩
    by_cases hqf : ref.principal = qualify pre n
    · rw [hqf]
      exact hfl
    refine ⟨d, by rw [hlk]; simp only [hqf, ↓reduceIte, hdl], ?_⟩
    have hqc : ref.principal ∉ ctors.map (fun c ↦ qualify pre c.1) := fun hc ↦ by
      rw [lookup_of_ctorClash hcl _ hc hqf] at hdl
      exact nomatch hdl
    rw [hpk]
    simp only [hqf, hqc, ↓reduceIte, hda]

/-! ## Declarations -/

/-- The elaboration of one declaration written in Geb mirrors {name}`Geb.Kernel.elabDecl` and
keeps {lit}`DeclsOk`, given elaborations of the uses of a declaration with type parameters at
opaque arguments that mirror each other. -/
theorem elabDecl_mirrors {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {grec : Tree → ModSt → Tree → ModSt} {lrec : ElabK}
    {s : ModSt} {st : ElabState} (hc : EmitCtx RR MR grec lrec s st) (pre : Ident) (kw : SExp)
    (hkw : Plain kw) (rest : List SExp) (hrest : ∀ c ∈ rest, Plain c) (hq : DeclsOk st)
    (huse : ∀ (n : Ident) (names : List Ident), names ≠ [] → ∀ ctors scope,
      ctorClash st.decls pre (qualify pre n) ctors = false →
      UsesAt RR MR grec lrec
        ((qualify pre n, ⟨names.length, qualify pre n⟩) ::
          ctorRefs pre ⟨names.length, qualify pre n⟩ ctors ++ st.polys)
        ((qualify pre n, ⟨names, kw, rest.tail, scope, pre⟩) :: st.decls) (qualify pre n)
        names.length) :
    Mirrors (fun s a ↦ StRel RR MR s a ∧ DeclsOk a)
      (GebBoot.«Modules.elabDecl» grec (nameTree pre) s (sexpTree (slist (kw :: rest))))
      (elabDecl lrec pre st (slist (kw :: rest))) := by
  have hfail : ∀ {e : String} {t : ModSt}, t = GebBoot.«Modules.stFail» →
      Mirrors (fun s a ↦ StRel RR MR s a ∧ DeclsOk a) t (.error e : Elab ElabState) :=
    fun h ↦ by subst h; rfl
  rcases rest with _ | ⟨x, rest⟩
  · obtain ⟨e, he⟩ := elabDecl_short lrec pre st kw
    rw [he, elabDecl_geb]
    exact hfail (gebElabDecl_short grec pre s kw)
  · have hx := hrest x List.mem_cons_self
    have hr : ∀ c ∈ rest, Plain c := fun c hc ↦ hrest c (List.mem_cons_of_mem _ hc)
    cases hl : x.label with
    | some n =>
      rw [eq_atom_of_plain hx hl]
      exact mirrors_mono (fun _ _ ⟨h, hp, hd⟩ ↦ ⟨h, declsOk_congr hp hd hq⟩)
        (elabDeclAtom_mirrors hc pre kw hkw n rest hr)
    | none =>
      have hcs := ((plain_node none x.children).mp
        (by rw [← hl, RoseTree.node_label_children]; exact hx)).2
      rw [← RoseTree.node_label_children x, hl]
      rcases hch : x.children with _ | ⟨h, ps⟩
      · obtain ⟨e, he⟩ := elabDecl_nil lrec pre st kw rest
        rw [show RoseTree.node none [] = slist [] from rfl, he, elabDecl_geb]
        exact hfail (gebElabDecl_nil grec pre s hc.rel.ok kw rest)
      · rw [hch] at hcs
        rw [show RoseTree.node none (h :: ps) = slist (h :: ps) from rfl]
        cases hn : (h.label.isSome && ps.all fun p ↦ p.label.isSome)
        · obtain ⟨e, he⟩ := elabDecl_list lrec pre st kw h ps rest hn
          rw [he, elabDecl_geb]
          exact hfail (gebElabDecl_list grec pre s hc.rel.ok kw h ps rest hn)
        · rw [Bool.and_eq_true] at hn
          obtain ⟨n, hn1⟩ := Option.isSome_iff_exists.mp hn.1
          obtain ⟨names, hns⟩ :=
            eq_map_atom ps (fun p hp ↦ hcs p (List.mem_cons_of_mem _ hp)) hn.2
          rw [eq_atom_of_plain (hcs h List.mem_cons_self) hn1, hns]
          have hm := elabDeclNames_mirrors grec lrec hc.rel pre kw n names rest hr (huse n names)
          cases names with
          | nil =>
            obtain ⟨e, he⟩ := elabDecl_polyGuard lrec pre st kw n [] rest
            rw [he] at hm ⊢
            simp only [List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte] at hm ⊢
            exact hm
          | cons m ms =>
            exact mirrors_mono (fun _ _ ⟨h, he⟩ ↦
              ⟨h, declsOk_ext hq hkw hr (List.cons_ne_nil _ _) he⟩) hm

end GebTests.Prototypes.Kernel.PolyMirror

end
