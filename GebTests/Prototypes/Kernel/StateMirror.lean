/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebTests.Prototypes.Kernel.InstancesMirror

set_option doc.verso true

/-!
# The state of the elaboration of modules written in Geb

The state of the elaboration of modules written in Geb, {lit}`bootstrap/modules.geb`, in the Lean
the bootstrap compiler emits ({lit}`GebBoot`), and the operations on it that declare names, read
a block's exports and emit forms, agree with their Lean counterparts in
{lit}`Geb/Prototypes/Kernel/Modules.lean`.

## Main definitions

* {lit}`Mirrors` — a state written in Geb mirrors the result of an elaboration in Lean: it has
  failed where Lean's has, and is related to Lean's state where Lean's has not.
* {lit}`StRel`, {lit}`PxRel` — a state written in Geb holds Lean's, given relations of the
  registries of modules and of the modules elaborated.
* {lit}`DeclRel`, {lit}`DeclEntry` — the entries of the names declared with type parameters hold
  Lean's declarations.
* {lit}`UseRel` — the relation the elaboration of the uses of a form keeps.

## Main statements

* {lit}`declare_mirrors`, {lit}`declareAll_mirrors` — the declaration of names mirrors
  {name}`Geb.Kernel.declare` and {name}`Geb.Kernel.declareAll`.
* {lit}`exportsOf_eq` — the reading of a block's exports is {name}`Geb.Kernel.exportsOf`.
* {lit}`emitRaw_rel` — the emission of a form without uses holds Lean's.
* {lit}`emitForm_mirrors` — the emission of a form mirrors {name}`Geb.Kernel.emitForm`, given
  elaborations of its uses that mirror each other.

## Implementation notes

The elaboration of a use is a parameter of {lit}`emitForm_mirrors`, as it is of
{name}`Geb.Kernel.emitForm`: the theorem is applied one level of nesting and instantiation at a
time. Its hypotheses that relate the declarations of names with type parameters to the names, and
that leave the form without uses where no such name is declared, are invariants of the
elaboration of a block.

## Tags

modules, elaboration, state, agreement, mirror
-/

@[expose] public section

namespace GebTests.Prototypes.Kernel.StateMirror

open Geb Geb.Kernel Document GebTests.Prototypes.Kernel.ModulesMirror
  GebTests.Prototypes.Kernel.SerializeMirror GebTests.Prototypes.Kernel.TrieMirror
  GebTests.Prototypes.Kernel.InstancesMirror
open Geb.Kernel.ModulesTests (sexpTree)
open Geb.FreeTopos.Internal.Encode (encOpt)

/-- The state of the elaboration written in Geb. -/
abbrev ModSt : Type :=
  Tree × Tree × List Tree × Tree × List Tree × List Tree × List Tree × Tree

/-- A state written in Geb mirrors the result of an elaboration in Lean: it has failed where
Lean's has, and is related to Lean's value where Lean's has not. -/
def Mirrors {α : Type} (R : ModSt → α → Prop) (s : ModSt) : Elab α → Prop
  | .ok a => s.1 = leaf 1 ∧ R s a
  | .error _ => s.1 = leaf 0

/-! ## Names -/

theorem moduleKeywords_eq : GebBoot.«Modules.moduleKeywords» = moduleKeywords.map nameTree :=
  rfl

theorem any_fst (V : Visible) (s : Ident) : V.any (·.1 == s) = (V.lookup s).isSome := by
  refine List.rec rfl (fun p V ih ↦ ?_) V
  rw [List.any_cons, ih, List.lookup_cons, beq_chars, beq_chars]
  cases h : decide (p.1 = s)
  · rw [decide_eq_false fun e ↦ of_decide_eq_false h e.symm]
    rfl
  · rw [decide_eq_true (of_decide_eq_true h).symm]
    rfl

theorem lookup_cons_ite {α : Type} (k s : Ident) (v : α) (V : List (Ident × α)) :
    ((k, v) :: V).lookup s = if s = k then some v else V.lookup s := by
  rw [List.lookup_cons, beq_chars]
  by_cases h : s = k
  · rw [decide_eq_true h, ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [decide_eq_false h, ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem lookup_append_single {α : Type} (V : List (Ident × α)) (x s : Ident) (fl : α)
    (hx : V.lookup x = none) :
    (V ++ [(x, fl)]).lookup s = if s = x then some fl else V.lookup s := by
  refine List.rec (motive := fun V ↦ V.lookup x = none →
    (V ++ [(x, fl)]).lookup s = if s = x then some fl else V.lookup s)
    (fun _ ↦ ?_) (fun ⟨k, v⟩ V ih hx ↦ ?_) V hx
  · rw [List.nil_append, lookup_cons_ite]
  · rw [lookup_cons_ite] at hx
    have hxk : x ≠ k := fun e ↦ by rw [ite_eq_left_of_eq_true _ _ (eq_true e)] at hx; cases hx
    rw [ite_eq_right_of_eq_false _ _ (eq_false hxk)] at hx
    rw [List.cons_append, lookup_cons_ite, lookup_cons_ite, ih hx]
    by_cases hk : s = k
    · subst hk
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl),
        ite_eq_right_of_eq_false _ _ (eq_false fun e ↦ hxk e.symm),
        ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk), ite_eq_right_of_eq_false _ _ (eq_false hk)]

theorem visRel_put {vis : Tree} {V : Visible} (hV : VisRel vis V) (x fl : Ident)
    (hx : V.lookup x = none) :
    VisRel (GebBoot.«Trie.put» (nameTree x) (nameTree fl) vis) (V ++ [(x, fl)]) := by
  intro s
  rw [find_put, lookup_append_single V x s fl hx]
  by_cases h : s = x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (congrArg nameTree h)),
      ite_eq_left_of_eq_true _ _ (eq_true h)]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun e ↦ h (nameTree_injective e)),
      ite_eq_right_of_eq_false _ _ (eq_false h), hV]

/-! ## Declaring names -/

theorem reservedNames_eq : GebBoot.«Reader.reservedNames» = reservedNames.map nameTree := rfl

theorem declare_lean (st : ElabState) (x fl : Ident) :
    declare st x fl = if ((st.vis.lookup x).isSome ||
      (reservedNames ++ moduleKeywords).contains x) = true then
        throw s!"{String.ofList x} is reserved or declared before"
      else pure { st with vis := st.vis ++ [(x, fl)] } := by
  unfold declare
  rw [any_fst]

/-- The declaration of a name written in Geb is {name}`Geb.Kernel.declare`. -/
theorem declare_eq (s : ModSt) (V : Visible) (hok : s.1 = leaf 1)
    (hV : VisRel (GebBoot.«Modules.stVis» s) V) (x fl : Ident) :
    GebBoot.«Modules.declare» s (nameTree x) (nameTree fl) =
      if ((V.lookup x).isSome || (reservedNames ++ moduleKeywords).contains x) = true then
        GebBoot.«Modules.stFail»
      else GebBoot.«Modules.withVis» s
        (GebBoot.«Trie.put» (nameTree x) (nameTree fl) (GebBoot.«Modules.stVis» s)) := by
  unfold GebBoot.«Modules.declare»
  rw [hok, hV, isSome_encOpt, Option.isSome_map, reservedNames_eq,
    isSome_indexOf, moduleKeywords_eq, isSome_indexOf, List.contains_append]
  simp only [ite_ofBool]
  cases (V.lookup x).isSome <;> cases reservedNames.contains x <;> cases moduleKeywords.contains x
    <;> rfl

/-! ## The state -/

/-- The tree of a member of a block written in Geb. -/
def memTree : Member → Tree
  | .decl fl => mk 0 [nameTree fl]
  | .sub path => mk 1 [nameTree path]

/-- An entry of the names declared with type parameters written in Geb holds a declaration of
Lean's under its name: it is labelled 1, and its children are the number of the parameters, the
name, the parameters, the keyword, the forms after the name, the names visible where it is
declared and the prefix of the block that declares it. -/
structure DeclEntry (t : Tree) (q : Ident) (d : PolyDecl) : Prop where
  /-- The entry is a declaration's. -/
  label : Const.label t = leaf 1
  /-- The number of the parameters. -/
  arity : Const.child t (leaf 0) = leaf d.params.length
  /-- The declaration's name. -/
  name : Const.child t (leaf 1) = nameTree q
  /-- The type parameters. -/
  params : Const.children (Const.child t (leaf 2)) = d.params.map nameTree
  /-- The keyword. -/
  kw : Const.child t (leaf 3) = sexpTree d.kw
  /-- The forms after the name. -/
  rest : Const.children (Const.child t (leaf 4)) = d.rest.map sexpTree
  /-- The names visible where it is declared. -/
  scope : VisRel (Const.child t (leaf 5)) d.scope
  /-- The prefix of the block that declares it. -/
  pre : Const.child t (leaf 6) = nameTree d.pre

/-- A trie of the names declared with type parameters holds Lean's declarations: a name's entry
is labelled 1 exactly where the name is declared, and then holds its declaration. -/
structure DeclRel (pl : Tree) (D : List (Ident × PolyDecl)) : Prop where
  /-- A name not declared has no entry labelled 1. -/
  none : ∀ q, D.lookup q = none →
    (if (GebBoot.«Prelude.isSome» (GebBoot.«Modules.polyAt» pl (nameTree q))).label ≠ 0 then
      Const.eq (Const.label (GebBoot.«Prelude.get» (GebBoot.«Modules.polyAt» pl (nameTree q))))
        (leaf 1)
    else leaf 0).label = 0
  /-- A name declared has an entry holding its declaration. -/
  some : ∀ q d, D.lookup q = some d →
    GebBoot.«Prelude.isSome» (GebBoot.«Modules.polyAt» pl (nameTree q)) = leaf 1 ∧
      DeclEntry (GebBoot.«Prelude.get» (GebBoot.«Modules.polyAt» pl (nameTree q))) q d

/-- The state of the declarations with type parameters written in Geb holds Lean's: the names
declared with them, the instances written, the type abbreviations and whether the block is
elaborated at opaque arguments, the instances of modules with parameters written, and that the
type abbreviations have no uses. -/
structure PxRel (px : Tree) (st : ElabState) : Prop where
  /-- The names declared with type parameters. -/
  polys : PolyRel (GebBoot.«Modules.pxPolys» px) st.polys
  /-- The declarations with type parameters. -/
  decls : DeclRel (GebBoot.«Modules.pxPolys» px) st.decls
  /-- The instances written. -/
  insts : ∀ i, GebBoot.«Prelude.isSome» (GebBoot.«Trie.find» (nameTree i)
    (GebBoot.«Modules.pxInsts» px)) = ofBool (st.insts.contains i)
  /-- The type abbreviations. -/
  abbrs : AbbrRel (GebBoot.«Modules.pxAbbrs» px) st.abbrs
  /-- Whether the block is elaborated at opaque arguments. -/
  generic : GebBoot.«Modules.pxGeneric» px = ofBool st.generic
  /-- The instances of modules with parameters written outside a form {lit}`(%generic …)`, the
  latest first. -/
  found : GebBoot.«Modules.pxFound» px = Const.node (leaf 0) (st.instances.map sexpTree).reverse
  /-- The type abbreviations have no uses. -/
  bare : ∀ q ∈ st.abbrs, Bare q.2

/-- A state written in Geb holds Lean's, given relations of the registries of modules and of the
modules elaborated: it has not failed, and its components hold Lean's, the lists the latest
first. -/
structure StRel (RR : Tree → List (Ident × ModDef) → Prop) (MR : List Tree → List ModNode → Prop)
    (s : ModSt) (st : ElabState) : Prop where
  /-- The state has not failed. -/
  ok : s.1 = leaf 1
  /-- The visible names. -/
  vis : VisRel (GebBoot.«Modules.stVis» s) st.vis
  /-- The declarations emitted. -/
  out : GebBoot.«Modules.stOut» s = (st.out.map sexpTree).reverse
  /-- The modules declared. -/
  reg : RR (GebBoot.«Modules.stReg» s) st.reg
  /-- The names the block's export lists name. -/
  ex : GebBoot.«Modules.stEx» s = st.exports.map nameTree
  /-- The block's members. -/
  mem : GebBoot.«Modules.stMem» s = (st.members.map memTree).reverse
  /-- The modules elaborated. -/
  mods : MR (GebBoot.«Modules.stMods» s) st.mods
  /-- The declarations with type parameters. -/
  px : PxRel (GebBoot.«Modules.stPx» s) st

theorem withVis_ok (s : ModSt) (hok : s.1 = leaf 1) (vis : Tree) :
    GebBoot.«Modules.withVis» s vis = GebBoot.«Modules.mkSt» vis (GebBoot.«Modules.stOut» s)
      (GebBoot.«Modules.stReg» s) (GebBoot.«Modules.stEx» s) (GebBoot.«Modules.stMem» s)
      (GebBoot.«Modules.stMods» s) (GebBoot.«Modules.stPx» s) := by
  unfold GebBoot.«Modules.withVis»
  rw [hok]
  rfl

/-- The declaration of a name written in Geb mirrors {name}`Geb.Kernel.declare`. -/
theorem declare_mirrors {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {s : ModSt} {st : ElabState} (h : StRel RR MR s st)
    (x fl : Ident) :
    Mirrors (StRel RR MR) (GebBoot.«Modules.declare» s (nameTree x) (nameTree fl))
      (declare st x fl) := by
  rw [declare_eq s st.vis h.ok h.vis, declare_lean]
  cases hc : ((st.vis.lookup x).isSome || (reservedNames ++ moduleKeywords).contains x)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true),
      ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), withVis_ok s h.ok]
    have hx : st.vis.lookup x = none := by
      rw [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hc
      exact hc.1
    exact ⟨rfl, rfl, visRel_put h.vis x fl hx, h.out, h.reg, h.ex, h.mem, h.mods,
      ⟨h.px.polys, h.px.decls, h.px.insts, h.px.abbrs, h.px.generic, h.px.found, h.px.bare⟩⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    rfl

/-! ## Folds of states -/

/-- A fold written in Geb in continuation-passing style is the left fold. -/
theorem foldr_cps {α σ : Type} (f : σ → α → σ) (es : List α) (s : σ) :
    Const.foldr (fun e (k : σ → σ) s ↦ k (f s e)) (fun s ↦ s) es s = es.foldl f s := by
  rw [Const.foldr]
  exact List.rec (motive := fun es ↦ ∀ s, List.foldr (fun e (k : σ → σ) s ↦ k (f s e))
    (fun s ↦ s) es s = es.foldl f s) (fun _ ↦ rfl) (fun e es ih s ↦ ih (f s e)) es s

/-- A left fold of steps written in Geb mirrors Lean's monadic fold of the steps they mirror,
where a failed state stays failed. -/
theorem mirrors_foldl {β γ : Type} (R : ModSt → ElabState → Prop) (enc : γ → β)
    (f : ModSt → β → ModSt) (g : ElabState → γ → Elab ElabState) (cs : List γ)
    (hok : ∀ s st, R s st → s.1 = leaf 1)
    (hstep : ∀ c ∈ cs, ∀ s st, R s st → Mirrors R (f s (enc c)) (g st c))
    (hfail : ∀ s b, s.1 = leaf 0 → f s b = s) :
    ∀ (s : ModSt) (st : ElabState), R s st →
      Mirrors R ((cs.map enc).foldl f s) (cs.foldlM g st) := by
  refine List.rec (motive := fun cs ↦ (∀ c ∈ cs, ∀ s st, R s st → Mirrors R (f s (enc c))
    (g st c)) → ∀ s st, R s st → Mirrors R ((cs.map enc).foldl f s) (cs.foldlM g st))
    (fun _ s st h ↦ ⟨hok s st h, h⟩) (fun c cs ih hs s st h ↦ ?_) cs hstep
  rw [List.map_cons, List.foldl_cons, List.foldlM_cons]
  have hc := hs c List.mem_cons_self s st h
  revert hc
  cases g st c with
  | error e =>
    intro hc
    have : ∀ bs : List β, bs.foldl f (f s (enc c)) = f s (enc c) := fun bs ↦
      List.rec rfl (fun b bs ihb ↦ by rw [List.foldl_cons, hfail _ b hc, ihb]) bs
    rw [this]
    exact hc
  | ok st' =>
    intro hc
    exact ih (fun c' hc' ↦ hs c' (List.mem_cons_of_mem _ hc')) _ st' hc.2

/-- The tree of a visible name and the name it denotes. -/
def pairTree (p : Ident × Ident) : Tree :=
  GebBoot.«Reader.node2» (leaf 0) (nameTree p.1) (nameTree p.2)

theorem declare_fail (s : ModSt) (n fl : Tree) (h : s.1 = leaf 0) :
    GebBoot.«Modules.declare» s n fl = s := by
  unfold GebBoot.«Modules.declare»
  rw [h]
  rfl

/-- The declaration of names written in Geb mirrors {name}`Geb.Kernel.declareAll`. -/
theorem declareAll_mirrors {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} (es : Visible) {s : ModSt} {st : ElabState}
    (h : StRel RR MR s st) :
    Mirrors (StRel RR MR) (GebBoot.«Modules.declareAll» s (es.map pairTree))
      (declareAll st es) := by
  change Mirrors _ (Const.foldr (fun e (k : ModSt → ModSt) s ↦
    k (GebBoot.«Modules.declare» s (Const.child e (leaf 0)) (Const.child e (leaf 1))))
    (fun s ↦ s) _ s) _
  rw [foldr_cps]
  refine mirrors_foldl _ pairTree _ (fun st (p : Ident × Ident) ↦ declare st p.1 p.2) es
    (fun _ _ h ↦ h.ok) (fun p _ s st h ↦ ?_) (fun s _ h ↦ declare_fail s _ _ h) s st h
  rw [pairTree, child_node2_zero, child_node2_one]
  exact declare_mirrors h p.1 p.2

/-! ## Exports -/

/-- The tree of the result of {name}`Geb.Kernel.exportsOf` written in Geb: the node of the
exports, or nothing where an export names nothing. -/
def exportsTree : Elab Visible → Tree
  | .ok es => encOpt (some (mk 0 (es.map pairTree)))
  | .error _ => encOpt none

/-- The step of the fold of {lit}`allSome`. -/
def allStep (m : Tree) (acc : Tree × List Tree) : Tree × List Tree :=
  (GebBoot.«Reader.both» m acc.1, GebBoot.«Prelude.get» m :: acc.2)

theorem foldr_allStep {V : Visible} (msg : Ident → String) : ∀ xs : List Ident,
    match xs.mapM (fun x ↦ (need (V.lookup x) (msg x)).map fun fl ↦ (x, fl)) with
    | .ok es => Const.foldr allStep (leaf 1, [])
        (xs.map fun x ↦ encOpt ((V.lookup x).map fun fl ↦ pairTree (x, fl))) =
        (leaf 1, es.map pairTree)
    | .error _ => (Const.foldr allStep (leaf 1, [])
        (xs.map fun x ↦ encOpt ((V.lookup x).map fun fl ↦ pairTree (x, fl)))).1 = leaf 0 := by
  intro xs
  refine List.rec rfl (fun x xs ih ↦ ?_) xs
  rw [List.mapM_cons, List.map_cons, Const.foldr, List.foldr_cons, ← Const.foldr]
  cases hx : V.lookup x with
  | none => rfl
  | some fl =>
    revert ih
    cases xs.mapM (fun x ↦ (need (V.lookup x) (msg x)).map fun fl ↦ (x, fl)) with
    | error e =>
      intro ih
      change (GebBoot.«Reader.both» _ _, _).1 = leaf 0
      rw [ih]
      rfl
    | ok es =>
      intro ih
      change allStep _ _ = _
      rw [ih]
      rfl

/-- The reading of a block's exports written in Geb is {name}`Geb.Kernel.exportsOf`. -/
theorem exportsOf_eq {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {s : ModSt} {st : ElabState} (h : StRel RR MR s st) :
    GebBoot.«Modules.exportsOf» s = exportsTree (exportsOf st) := by
  have hmap : Const.foldr (fun n acc ↦ (let r := GebBoot.«Trie.find» n (GebBoot.«Modules.stVis» s)
      if (GebBoot.«Prelude.isSome» r).label ≠ 0 then GebBoot.«Prelude.some»
        (GebBoot.«Reader.node2» (leaf 0) n (GebBoot.«Prelude.get» r))
      else GebBoot.«Prelude.none») :: acc) [] (GebBoot.«Modules.stEx» s) =
      st.exports.map fun x ↦ encOpt ((st.vis.lookup x).map fun fl ↦ pairTree (x, fl)) := by
    rw [h.ex, Const.foldr, List.foldr_map]
    refine List.rec rfl (fun x xs ih ↦ ?_) st.exports
    rw [List.foldr_cons, ih, List.map_cons]
    congr 1
    dsimp only
    rw [h.vis, isSome_encOpt, ite_ofBool]
    cases st.vis.lookup x with
    | none => rfl
    | some fl =>
      rw [Option.map_some, Option.isSome_some]
      simp only [↓reduceIte]
      rw [get_encOpt]
      rfl
  change GebBoot.«Reader.allSome» _ = _
  rw [hmap]
  have hf := foldr_allStep (V := st.vis)
    (fun x ↦ s!"the export {String.ofList x} names nothing") st.exports
  unfold exportsOf
  revert hf
  cases st.exports.mapM (fun x ↦ (need (st.vis.lookup x)
    s!"the export {String.ofList x} names nothing").map fun fl ↦ (x, fl)) with
  | error e =>
    intro hf
    change (if (Const.foldr allStep _ _).1.label ≠ 0 then _ else _) = _
    rw [hf]
    rfl
  | ok es =>
    intro hf
    change (if (Const.foldr allStep (leaf 1, []) _).1.label ≠ 0 then GebBoot.«Prelude.some»
      (Const.node (leaf 0) (Const.foldr allStep (leaf 1, []) _).2) else _) = _
    rw [hf]
    rfl

/-! ## Emitting forms -/

theorem lookup_append_of_isSome {α : Type} (V : List (Ident × α)) (x s : Ident) (v : α)
    (hx : (V.lookup x).isSome) : (V ++ [(x, v)]).lookup s = V.lookup s := by
  rw [List.lookup_append, lookup_cons_ite, List.lookup_nil]
  by_cases hs : s = x
  · subst hs
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hx
    rw [hw]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs), Option.or_none]

/-- A trie holding an association list holds it with a pair appended, where the trie keeps a
name it holds. -/
theorem find_putNew {α : Type} (enc : α → Tree) {t : Tree} {V : List (Ident × α)}
    (h : ∀ s, GebBoot.«Trie.find» (nameTree s) t = encOpt ((V.lookup s).map enc)) (x : Ident)
    (v : α) (s : Ident) :
    GebBoot.«Trie.find» (nameTree s) (GebBoot.«Trie.putNew» (nameTree x) (enc v) t) =
      encOpt (((V ++ [(x, v)]).lookup s).map enc) := by
  rw [putNew_eq, h x, isSome_encOpt, Option.isSome_map, ite_ofBool]
  cases hx : (V.lookup x).isSome
  · rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), find_put,
      lookup_append_single V x s v
        (Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hx))]
    by_cases hs : s = x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (congrArg nameTree hs)),
        ite_eq_left_of_eq_true _ _ (eq_true hs)]
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun e ↦ hs (nameTree_injective e)),
        ite_eq_right_of_eq_false _ _ (eq_false hs), h]
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), lookup_append_of_isSome V x s v hx, h]

/-- The type abbreviations after a form is emitted, as {name}`Geb.Kernel.emitForm` records
them. -/
def abbrsAfter (abbrs : Abbrs) (f : SExp) : Abbrs :=
  match f.label, f.children with
  | none, [kw, n, A] =>
    match n.label with
    | some s => if isKw kw "deftype" then abbrs ++ [(s, expandAbbrs abbrs A)] else abbrs
    | none => abbrs
  | _, _ => abbrs

/-- The state after a form is emitted with members of the block, as {name}`Geb.Kernel.emitForm`
leaves it. -/
def emitted (st : ElabState) (f : SExp) (mem : List Member) : ElabState :=
  { st with out := st.out ++ [f], members := st.members ++ mem, abbrs := abbrsAfter st.abbrs f }

/-- The state of the declarations with type parameters after a form is emitted, written in Geb:
the type abbreviation the form declares, if any, recorded. -/
def abbrPx (px e : Tree) : Tree :=
  if (if (GebBoot.«Reader.isList» e).label ≠ 0 then
      if (Const.eq (Const.arity e) (leaf 3)).label ≠ 0 then
        if (GebBoot.«Reader.named» (Const.child e (leaf 0)) GebBoot.«Reader.kwDeftype»).label ≠ 0
        then GebBoot.«Reader.isAtom» (Const.child e (leaf 1))
        else leaf 0
      else leaf 0
    else leaf 0).label ≠ 0 then
    GebBoot.«Modules.pxMk» (GebBoot.«Modules.pxPolys» px) (GebBoot.«Modules.pxInsts» px)
      (GebBoot.«Trie.putNew» (GebBoot.«Reader.nameOf» (Const.child e (leaf 1)))
        (GebBoot.«Modules.expandAbbrs» (GebBoot.«Modules.pxAbbrs» px) (Const.child e (leaf 2)))
        (GebBoot.«Modules.pxAbbrs» px))
      (GebBoot.«Modules.pxGeneric» px) (GebBoot.«Modules.pxFound» px)
  else px

theorem emitRaw_ok (s : ModSt) (hok : s.1 = leaf 1) (e : Tree) (mem : List Tree) :
    GebBoot.«Modules.emitRaw» s e mem = GebBoot.«Modules.mkSt» (GebBoot.«Modules.stVis» s)
      (e :: GebBoot.«Modules.stOut» s) (GebBoot.«Modules.stReg» s) (GebBoot.«Modules.stEx» s)
      (mem ++ GebBoot.«Modules.stMem» s) (GebBoot.«Modules.stMods» s)
      (abbrPx (GebBoot.«Modules.stPx» s) e) := by
  unfold GebBoot.«Modules.emitRaw»
  rw [hok, ← append_eq]
  rfl

theorem child_pxMk (a b c d e : Tree) (i : ℕ) :
    Const.child (GebBoot.«Modules.pxMk» a b c d e) (leaf i) = [a, b, c, d, e].getD i (leaf 0) := by
  rw [child_eq]
  rfl

theorem mem_of_lookup {α : Type} (V : List (Ident × α)) (s : Ident) (v : α)
    (h : V.lookup s = some v) : (s, v) ∈ V := by
  revert h
  refine List.rec (fun h ↦ nomatch h) (fun ⟨k, w⟩ V ih h ↦ ?_) V
  rw [lookup_cons_ite] at h
  by_cases hs : s = k
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs), Option.some.injEq] at h
    rw [hs, h]
    exact List.mem_cons_self
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at h
    exact List.mem_cons_of_mem _ (ih h)

theorem bare_expandAbbrs {A : Abbrs} (hA : ∀ q ∈ A, Bare q.2) :
    ∀ e : SExp, Bare e → Bare (expandAbbrs A e) :=
  RoseTree.ind fun a cs ih h ↦ by
    rw [bare_node] at h
    cases a with
    | some s =>
      obtain rfl := h.1 rfl
      rw [show RoseTree.node (some s) [] = atom s from rfl, expandAbbrs_atom]
      cases hl : A.lookup s with
      | none => exact (bare_node _ _).mpr ⟨fun _ ↦ rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
      | some v => exact hA (s, v) (mem_of_lookup A s v hl)
    | none =>
      rw [← slist, expandAbbrs_slist, slist, bare_node]
      refine ⟨fun h ↦ (nomatch h), fun c hc ↦ ?_⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      exact ih d hd (h.2 d hd)

theorem pxRel_unchanged {px : Tree} {st : ElabState} (h : PxRel px st) (f : SExp)
    (mem : List Member) (hp : abbrPx px (sexpTree f) = px)
    (ha : abbrsAfter st.abbrs f = st.abbrs) :
    PxRel (abbrPx px (sexpTree f)) (emitted st f mem) := by
  rw [hp]
  refine ⟨h.polys, h.decls, h.insts, ?_, h.generic, h.found, ?_⟩
  · change AbbrRel _ (abbrsAfter st.abbrs f)
    rw [ha]
    exact h.abbrs
  · change ∀ q ∈ abbrsAfter st.abbrs f, _
    rw [ha]
    exact h.bare

theorem pxRel_abbrPx {px : Tree} {st : ElabState} (h : PxRel px st) (f : SExp) (hf : Bare f)
    (mem : List Member) : PxRel (abbrPx px (sexpTree f)) (emitted st f mem) := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, f = RoseTree.node a cs :=
    ⟨f.label, f.children, (RoseTree.node_label_children f).symm⟩
  rw [bare_node] at hf
  cases a with
  | some s =>
    obtain rfl := hf.1 rfl
    refine pxRel_unchanged h _ mem ?_ rfl
    rw [show RoseTree.node (some s) [] = atom s from rfl, sexpTree_atom]
    rfl
  | none =>
    rcases cs with _ | ⟨kw, _ | ⟨n, _ | ⟨A, _ | ⟨x, rest⟩⟩⟩⟩
    · exact pxRel_unchanged h _ mem (by rw [← slist, sexpTree_slist]; rfl) rfl
    · exact pxRel_unchanged h _ mem (by rw [← slist, sexpTree_slist]; rfl) rfl
    · exact pxRel_unchanged h _ mem (by rw [← slist, sexpTree_slist]; rfl) rfl
    · have hn : Bare n := hf.2 n (List.mem_cons_of_mem _ List.mem_cons_self)
      have hA : Bare A :=
        hf.2 A (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hp : abbrPx px (sexpTree (RoseTree.node none [kw, n, A])) =
          if (if (GebBoot.«Reader.named» (sexpTree kw) (nameTree "deftype".toList)).label ≠ 0
            then GebBoot.«Reader.isAtom» (sexpTree n) else leaf 0).label ≠ 0 then
            GebBoot.«Modules.pxMk» (GebBoot.«Modules.pxPolys» px) (GebBoot.«Modules.pxInsts» px)
              (GebBoot.«Trie.putNew» (GebBoot.«Reader.nameOf» (sexpTree n))
                (GebBoot.«Modules.expandAbbrs» (GebBoot.«Modules.pxAbbrs» px) (sexpTree A))
                (GebBoot.«Modules.pxAbbrs» px))
              (GebBoot.«Modules.pxGeneric» px) (GebBoot.«Modules.pxFound» px)
          else px := by
        rw [← slist, sexpTree_slist]
        rfl
      have ha : abbrsAfter st.abbrs (RoseTree.node none [kw, n, A]) = match n.label with
          | some s =>
            if isKw kw "deftype" then st.abbrs ++ [(s, expandAbbrs st.abbrs A)] else st.abbrs
          | none => st.abbrs := rfl
      rw [named_eq, ite_ofBool, isAtom_sexpTree] at hp
      cases hk : isKw kw "deftype"
      · rw [hk] at ha
        refine pxRel_unchanged h _ mem ?_ ?_
        · rw [hp, hk]
          rfl
        · rw [ha]
          cases n.label <;> rfl
      · obtain ⟨b, ds, rfl⟩ : ∃ b ds, n = RoseTree.node b ds :=
          ⟨n.label, n.children, (RoseTree.node_label_children n).symm⟩
        rw [bare_node] at hn
        cases b with
        | none =>
          exact pxRel_unchanged h _ mem (by rw [hp, hk]; rfl) (by rw [ha]; rfl)
        | some t =>
          obtain rfl := hn.1 rfl
          rw [show RoseTree.node (some t) [] = atom t from rfl] at hp ha ⊢
          rw [hp, hk]
          simp only [↓reduceIte, label_atom, Option.isSome_some, ofBool]
          have ha' : abbrsAfter st.abbrs (RoseTree.node none [kw, atom t, A]) =
              st.abbrs ++ [(t, expandAbbrs st.abbrs A)] := by
            rw [ha, hk]
            rfl
          rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [label_leaf]; exact Nat.one_ne_zero)),
            nameOf_atom, expandAbbrs_eq h.abbrs A hA]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · change PolyRel (Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 0)) _
            rw [child_pxMk]
            exact h.polys
          · change DeclRel (Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 0)) _
            rw [child_pxMk]
            exact h.decls
          · change ∀ i, GebBoot.«Prelude.isSome» (GebBoot.«Trie.find» (nameTree i)
              (Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 1))) = _
            rw [child_pxMk]
            exact h.insts
          · change AbbrRel (Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 2))
              (abbrsAfter st.abbrs (RoseTree.node none [kw, atom t, A]))
            rw [child_pxMk, ha']
            exact find_putNew sexpTree h.abbrs t _
          · change Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 3) = _
            rw [child_pxMk]
            exact h.generic
          · change Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 4) = _
            rw [child_pxMk]
            exact h.found
          · change ∀ q ∈ abbrsAfter st.abbrs (RoseTree.node none [kw, atom t, A]), _
            rw [ha']
            intro q hq
            rcases List.mem_append.mp hq with hq | hq
            · exact h.bare q hq
            · rw [List.mem_singleton.mp hq]
              exact bare_expandAbbrs h.bare A hA
    · refine pxRel_unchanged h _ mem (by rw [← slist, sexpTree_slist]; rfl) ?_
      unfold abbrsAfter
      rw [RoseTree.label_node, RoseTree.children_node]

/-- The emission of a form written in Geb, as it is, holds {name}`emitted`. -/
theorem emitRaw_rel {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {s : ModSt} {st : ElabState} (h : StRel RR MR s st)
    (f : SExp) (hf : Bare f) (mem : List Member) :
    StRel RR MR (GebBoot.«Modules.emitRaw» s (sexpTree f) ((mem.map memTree).reverse))
      (emitted st f mem) := by
  rw [emitRaw_ok s h.ok]
  refine ⟨rfl, h.vis, ?_, h.reg, h.ex, ?_, h.mods, pxRel_abbrPx h.px f hf mem⟩
  · change sexpTree f :: GebBoot.«Modules.stOut» s = ((st.out ++ [f]).map sexpTree).reverse
    rw [h.out, List.map_append, List.reverse_append]
    rfl
  · change (mem.map memTree).reverse ++ GebBoot.«Modules.stMem» s =
      ((st.members ++ mem).map memTree).reverse
    rw [h.mem, List.map_append, List.reverse_append]

/-! ## Uses of a form -/

theorem outTree_bare : ∀ e : SExp, Bare e → outTree e = sexpTree e :=
  RoseTree.ind fun a cs ih h ↦ by
    rw [bare_node] at h
    cases a with
    | none =>
      rw [← slist, outTree_slist, sexpTree_slist]
      exact congrArg (mk 2) (List.map_congr_left fun c hc ↦ ih c hc (h.2 c hc))
    | some s =>
      rw [h.1 rfl, ← atom, outTree_atom]

theorem nameUses_bare (A : Abbrs) : ∀ e : SExp, Bare e → nameUses A e = (e, []) :=
  RoseTree.ind fun a cs ih h ↦ by
    rw [bare_node] at h
    rw [nameUses_node]
    cases a with
    | none =>
      have hm : cs.map (nameUses A) = cs.map fun c ↦ (c, ([] : List SExp)) :=
        List.map_congr_left fun c hc ↦ ih c hc (h.2 c hc)
      rw [nameUsesStep_none, hm]
      simp only [List.map_map, Function.comp_def, List.map_id', List.flatMap_map]
      exact congrArg _ (List.rec rfl (fun _ _ ih ↦ ih) cs)
    | some s =>
      rw [h.1 rfl]
      rfl

/-- The uses {name}`Geb.Kernel.nameUses` lists are each a name over arguments without uses,
where the type abbreviations have none. -/
theorem uses_shape {A : Abbrs} (hA : ∀ q ∈ A, Bare q.2) : ∀ e : SExp, UseShape e →
    ∀ u ∈ (nameUses A e).2, ∃ p args, u = RoseTree.node (some p) args ∧ ∀ a ∈ args, Bare a :=
  RoseTree.ind fun a cs ih hu ↦ by
    rw [useShape_node] at hu
    rw [nameUses_node]
    have hcs : ∀ u ∈ (cs.map (nameUses A)).flatMap Prod.snd,
        ∃ p args, u = RoseTree.node (some p) args ∧ ∀ a ∈ args, Bare a := by
      intro u hu'
      obtain ⟨r, hr, hur⟩ := List.mem_flatMap.mp hu'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
      exact ih c hc (hu.2 c hc) u hur
    cases a with
    | none =>
      rw [nameUsesStep_none]
      exact hcs
    | some s =>
      cases cs with
      | nil =>
        intro u hu'
        rw [List.map_nil, nameUsesStep_some_nil] at hu'
        exact absurd hu' List.not_mem_nil
      | cons d args =>
        rw [List.map_cons, nameUsesStep_some_cons]
        intro u hu'
        rcases List.mem_append.mp hu' with h1 | h1
        · exact hcs u (by rw [List.map_cons]; exact h1)
        · rw [List.mem_singleton] at h1
          subst h1
          obtain ⟨hd0, hd1⟩ := hu.1 rfl d rfl
          obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hd1
          obtain rfl : d = atom q := by
            rw [← RoseTree.node_label_children d, hq, hd0]
            rfl
          refine ⟨q, _, by rw [nameUses_atom]; rfl, fun x hx ↦ ?_⟩
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
          exact bare_expandAbbrs hA _ (bare_nameUses A c)

/-! ## Emitting forms with uses -/

/-- One use elaborated by {name}`Geb.Kernel.emitForm`, the users of its instances recorded as
{lit}`user`. -/
def leanUseStep (rec : ElabK) (user : Ident) (st : ElabState) (u : SExp) : Elab ElabState := do
  let name ← need u.label "a use names no declaration"
  let d ← need (st.decls.lookup name) s!"{String.ofList name} takes no type arguments"
  if d.params.length != u.children.length then
    throw s!"{String.ofList name} is used at {u.children.length} types and takes \
      {d.params.length}"
  let inst := instName name u.children
  if st.insts.contains inst then pure st
  else do
    let st ← rec [] st u
    let ctors := if isKw d.kw "data" then
        d.rest.filterMap fun c ↦ c.children.head?.bind (·.label) else []
    pure { st with users := st.users ++
      (inst :: ctors.map fun c ↦ instName (qualify d.pre c) u.children).map (·, user) }

theorem emitForm_lean (rec : ElabK) (st : ElabState) (form : SExp) (mem : List Member) :
    emitForm rec st form mem = (do
      let st' ← (nameUses st.abbrs form).2.foldlM
        (leanUseStep rec (((nameUses st.abbrs form).1.children[1]?.bind (·.label)).getD [])) st
      pure (emitted st' (nameUses st.abbrs form).1 mem)) := rfl

/-- One use elaborated by the emission of a form written in Geb. -/
def gebUseStep (grec : Tree → ModSt → Tree → ModSt) (s : ModSt) (u : Tree) : ModSt :=
  if s.1.label ≠ 0 then
    if (if (GebBoot.«Prelude.isSome» (GebBoot.«Modules.polyAt» (GebBoot.«Modules.stPolys» s)
        (Const.child u (leaf 0)))).label ≠ 0 then
        Const.eq (Const.child (GebBoot.«Prelude.get» (GebBoot.«Modules.polyAt»
          (GebBoot.«Modules.stPolys» s) (Const.child u (leaf 0)))) (leaf 0))
          (GebBoot.«Prelude.length» (GebBoot.«Prelude.drop» (leaf 1) (Const.children u)))
      else leaf 0).label ≠ 0 then
      if (GebBoot.«Prelude.isSome» (GebBoot.«Trie.find» (GebBoot.«Modules.instName»
          (Const.child u (leaf 0)) (GebBoot.«Prelude.drop» (leaf 1) (Const.children u)))
          (GebBoot.«Modules.pxInsts» (GebBoot.«Modules.stPx» s)))).label ≠ 0 then s
      else grec (Const.node (leaf 0) []) s u
    else GebBoot.«Modules.stFail»
  else s

theorem emitForm_geb (grec : Tree → ModSt → Tree → ModSt) (s : ModSt) (e : Tree)
    (mem : List Tree) :
    GebBoot.«Modules.emitForm» grec s e mem =
      if (if s.1.label ≠ 0 then Const.arity (GebBoot.«Modules.stPolys» s) else leaf 0).label ≠ 0
      then
        GebBoot.«Modules.emitRaw»
          ((Const.children (Const.child (GebBoot.«Modules.nameUses»
            (GebBoot.«Modules.pxAbbrs» (GebBoot.«Modules.stPx» s)) e) (leaf 1))).foldl
            (gebUseStep grec) s)
          (Const.child (GebBoot.«Modules.nameUses»
            (GebBoot.«Modules.pxAbbrs» (GebBoot.«Modules.stPx» s)) e) (leaf 0)) mem
      else GebBoot.«Modules.emitRaw» s e mem := by
  rw [← foldr_cps]
  rfl

/-- The relation the elaboration of the uses of a form keeps: the states are related, and the
names declared with type parameters and their declarations are those of a state given. -/
def UseRel (RR : Tree → List (Ident × ModDef) → Prop) (MR : List Tree → List ModNode → Prop)
    (st₀ : ElabState) (s : ModSt) (st : ElabState) : Prop :=
  StRel RR MR s st ∧ st.polys = st₀.polys ∧ st.decls = st₀.decls

/-- One use elaborated written in Geb mirrors Lean's, where the use names a declaration exactly
where it names a name declared with type parameters, at the number of its parameters. -/
theorem useStep_mirrors {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} (grec : Tree → ModSt → Tree → ModSt) (lrec : ElabK)
    (st₀ : ElabState) (user : Ident)
    (hrec : ∀ s st p args, UseRel RR MR st₀ s st → (∀ a ∈ args, Bare a) →
      (∀ d, st₀.decls.lookup p = some d → d.params.length = args.length) →
      Mirrors (UseRel RR MR st₀)
        (grec (Const.node (leaf 0) []) s (useTree (RoseTree.node (some p) args)))
        (lrec [] st (RoseTree.node (some p) args)))
    (p : Ident) (args : List SExp) (hargs : ∀ a ∈ args, Bare a)
    (hD : (st₀.decls.lookup p).map (·.params.length) = (st₀.polys.lookup p).map (·.arity))
    (s : ModSt) (st : ElabState) (h : UseRel RR MR st₀ s st) :
    Mirrors (UseRel RR MR st₀) (gebUseStep grec s (useTree (RoseTree.node (some p) args)))
      (leanUseStep lrec user st (RoseTree.node (some p) args)) := by
  obtain ⟨hs, hP, hDe⟩ := h
  rw [← hP, ← hDe] at hD
  unfold gebUseStep leanUseStep
  have hc : ∀ (l : ℕ) (x : Tree) (xs : List Tree), Const.child (mk l (x :: xs)) (leaf 0) = x :=
    fun l x xs ↦ by rw [child_eq, RoseTree.children_node]; rfl
  rw [hs.ok, useTree_node, hc, children_mk, Option.getD_some, drop_eq, List.drop_one,
    List.tail_cons, instName_eq, length_eq, List.length_map]
  simp only [RoseTree.label_node, RoseTree.children_node, need, pure_bind]
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [label_leaf]; exact Nat.one_ne_zero)),
    show GebBoot.«Modules.stPolys» s = GebBoot.«Modules.pxPolys» (GebBoot.«Modules.stPx» s)
      from rfl, hs.px.polys.isSome, hs.px.insts, ite_ofBool]
  cases hd : st.decls.lookup p with
  | none =>
    have hq : st.polys.lookup p = none := by
      rw [hd, Option.map_none] at hD
      cases hq : st.polys.lookup p
      · rfl
      · rw [hq, Option.map_some] at hD
        exact (nomatch hD)
    rw [hq]
    rfl
  | some d =>
    obtain ⟨r, hr, hra⟩ : ∃ r, st.polys.lookup p = some r ∧ r.arity = d.params.length := by
      rw [hd, Option.map_some] at hD
      cases hq : st.polys.lookup p with
      | none =>
        rw [hq, Option.map_none] at hD
        exact (nomatch hD)
      | some r =>
        rw [hq, Option.map_some, Option.some.injEq] at hD
        exact ⟨r, rfl, hD.symm⟩
    rw [hr, Option.isSome_some, ite_eq_left_of_eq_true _ _ (eq_true rfl),
      (hs.px.polys.entry p r hr).1, eq_ofBool, ite_ofBool, hra]
    simp only [pure_bind, bne]
    by_cases hn : (d.params.length == args.length) = true
    · simp only [hn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ite_ofBool]
      cases hi : st.insts.contains (instName p args)
      · have hm := hrec s st p args ⟨hs, hP, hDe⟩ hargs fun d' hd' ↦ by
          rw [← hDe, hd, Option.some.injEq] at hd'
          rw [← hd']
          exact Nat.eq_of_beq_eq_true hn
        rw [useTree_node, Option.getD_some] at hm
        simp only [Bool.false_eq_true, ↓reduceIte]
        revert hm
        cases lrec [] st (RoseTree.node (some p) args) with
        | error e => exact id
        | ok st' =>
          intro ⟨hok, hs', hp', hd'⟩
          exact ⟨hok, ⟨hs'.ok, hs'.vis, hs'.out, hs'.reg, hs'.ex, hs'.mem, hs'.mods,
            ⟨hs'.px.polys, hs'.px.decls, hs'.px.insts, hs'.px.abbrs, hs'.px.generic,
              hs'.px.found, hs'.px.bare⟩⟩, hp', hd'⟩
      · exact ⟨hs.ok, hs, hP, hDe⟩
    · rw [Bool.not_eq_true] at hn
      simp only [hn, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      rfl

theorem emitRaw_fail (s : ModSt) (h : s.1 = leaf 0) (e : Tree) (mem : List Tree) :
    GebBoot.«Modules.emitRaw» s e mem = s := by
  unfold GebBoot.«Modules.emitRaw»
  rw [h]
  rfl

theorem gebUseStep_fail (grec : Tree → ModSt → Tree → ModSt) (s : ModSt) (u : Tree)
    (h : s.1 = leaf 0) : gebUseStep grec s u = s := by
  unfold gebUseStep
  rw [h]
  rfl

/-- The emission of a renamed form written in Geb mirrors {name}`Geb.Kernel.emitForm`, given
elaborations of uses that mirror each other and keep the names declared with type parameters,
where the type abbreviations have no uses, each use names a declaration exactly where it names a
name declared with type parameters, at the number of its parameters, and the form has no uses
where no name is declared with type parameters. -/
theorem emitForm_mirrors {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} (grec : Tree → ModSt → Tree → ModSt) (lrec : ElabK)
    {s : ModSt} {st : ElabState} (h : StRel RR MR s st)
    (hrec : ∀ s' st' p args, UseRel RR MR st s' st' → (∀ a ∈ args, Bare a) →
      (∀ d, st.decls.lookup p = some d → d.params.length = args.length) →
      Mirrors (UseRel RR MR st)
        (grec (Const.node (leaf 0) []) s' (useTree (RoseTree.node (some p) args)))
        (lrec [] st' (RoseTree.node (some p) args)))
    (hAB : ∀ q ∈ st.abbrs, Bare q.2) (form : SExp) (hu : UseShape form)
    (hD : ∀ u ∈ (nameUses st.abbrs form).2, ∀ p ∈ u.label,
      (st.decls.lookup p).map (·.params.length) = (st.polys.lookup p).map (·.arity))
    (h0 : (∀ x, st.polys.lookup x = none) → Bare form) (mem : List Member) :
    Mirrors (UseRel RR MR st)
      (GebBoot.«Modules.emitForm» grec s (outTree form) ((mem.map memTree).reverse))
      (emitForm lrec st form mem) := by
  rw [emitForm_geb, emitForm_lean, h.ok, ite_eq_left_of_eq_true
    (Const.arity (GebBoot.«Modules.stPolys» s)) (leaf 0)
    (eq_true (by rw [label_leaf]; exact Nat.one_ne_zero))]
  by_cases ha : (Const.arity (GebBoot.«Modules.stPolys» s)).label ≠ 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ha), nameUses_eq h.px.abbrs form hu, usesTree,
      child_node2_one, child_node2_zero, children_mk]
    have hf := mirrors_foldl (UseRel RR MR st) useTree (gebUseStep grec)
      (leanUseStep lrec (((nameUses st.abbrs form).1.children[1]?.bind (·.label)).getD []))
      (nameUses st.abbrs form).2 (fun _ _ h ↦ h.1.ok) (fun c hc s' st' h' ↦ by
        obtain ⟨p, args, rfl, hargs⟩ := uses_shape hAB form hu c hc
        exact useStep_mirrors grec lrec st _ hrec p args hargs (hD _ hc p rfl) s' st' h')
      (fun s' b h' ↦ gebUseStep_fail grec s' b h') s st ⟨h, rfl, rfl⟩
    revert hf
    cases (nameUses st.abbrs form).2.foldlM
      (leanUseStep lrec (((nameUses st.abbrs form).1.children[1]?.bind (·.label)).getD [])) st with
    | error e =>
      intro hf
      rw [emitRaw_fail _ hf]
      exact hf
    | ok st' =>
      intro ⟨_, hs', hp', hd'⟩
      have he := emitRaw_rel hs' _ (bare_nameUses st.abbrs form) mem
      exact ⟨he.ok, he, hp', hd'⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]
    have hb : Bare form := h0 fun x ↦ by
      have hx := h.px.polys.isSome x
      change ¬ (Const.arity (GebBoot.«Modules.pxPolys» (GebBoot.«Modules.stPx» s))).label ≠ 0
        at ha
      unfold GebBoot.«Modules.polyAt» at hx
      rw [ite_eq_right_of_eq_false _ _ (eq_false ha)] at hx
      cases hq : st.polys.lookup x
      · rfl
      · rw [hq] at hx
        exact absurd (congrArg RoseTree.label hx) Nat.zero_ne_one
    rw [nameUses_bare _ form hb, outTree_bare form hb]
    have he := emitRaw_rel h form hb mem
    exact ⟨he.ok, he, rfl, rfl⟩

end GebTests.Prototypes.Kernel.StateMirror

end
