/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebTests.Prototypes.Kernel.ImportMirror
public import GebTests.Prototypes.Kernel.DeclMirror

set_option doc.verso true

/-!
# The elaboration of a block's forms written in Geb

The elaboration of one form of a block in the elaboration of modules written in Geb,
{lit}`bootstrap/modules.geb`, in the Lean the bootstrap compiler emits ({lit}`GebBoot`), agrees
with its Lean counterpart {name}`Geb.Kernel.elabStep` in
{lit}`Geb/Prototypes/Kernel/Modules.lean`.

## Main definitions

* {lit}`TrieRel` — a trie holds an association list, its entries related to the list's values.
* {lit}`ModRel` — an entry of the registry of modules written in Geb holds a module of Lean's.
* {lit}`RegRel` — the registry of modules written in Geb holds Lean's.
* {lit}`ModsRel` — the modules elaborated written in Geb are Lean's.

## Main statements

* {lit}`trieRel_putNew` — a trie holding a list holds it with a pair appended, where the trie
  keeps a name it holds.
* {lit}`plain_expandTelescopes` — the expansion of named telescopes keeps the domain
  {lit}`Plain`.
* {lit}`elabExport_mirrors` — the elaboration of an export mirrors Lean's.
* {lit}`elabImport_mirrors` — the elaboration of an import of a module without parameters
  mirrors Lean's.
* {lit}`elabInterface_mirrors` — the elaboration of an interface mirrors Lean's.
* {lit}`elabModulePlain_mirrors` — the elaboration of a module without parameters mirrors
  Lean's, given elaborations of its forms that mirror each other.

## Implementation notes

The elaboration of a module's forms one level of nesting further in is a hypothesis, as it is a
parameter of {name}`Geb.Kernel.elabStep`, so that the theorems are applied one level of nesting
at a time. A property of Lean's states that the elaboration of a module keeps is a parameter, so
that the invariants the elaboration of declarations needs are carried through a module's
block.

## Tags

modules, elaboration, registry, agreement, mirror
-/

@[expose] public section

namespace GebTests.Prototypes.Kernel.StepMirror

open Geb Geb.Kernel Document GebTests.Prototypes.Kernel.ModulesMirror
  GebTests.Prototypes.Kernel.SerializeMirror GebTests.Prototypes.Kernel.TrieMirror
  GebTests.Prototypes.Kernel.InstancesMirror GebTests.Prototypes.Kernel.StateMirror
  GebTests.Prototypes.Kernel.DeclMirror GebTests.Prototypes.Kernel.ImportMirror
open Geb.Kernel.ModulesTests (sexpTree)
open Geb.FreeTopos.Internal.Encode (encOpt)

/-! ## The registry of modules -/

/-- A trie holds an association list, each entry related to the value the list holds under its
name: a name absent from the list has no entry, and a name present has one related to the first
value under it. -/
def TrieRel {α : Type} (E : Tree → α → Prop) (t : Tree) (V : List (Ident × α)) : Prop :=
  ∀ s, match V.lookup s with
    | none => GebBoot.«Trie.find» (nameTree s) t = encOpt none
    | some v => ∃ u, GebBoot.«Trie.find» (nameTree s) t = encOpt (some u) ∧ E u v

/-- A trie holding an association list holds it with a pair appended, where the trie keeps a
name it holds. -/
theorem trieRel_putNew {α : Type} {E : Tree → α → Prop} {t : Tree} {V : List (Ident × α)}
    (h : TrieRel E t V) (x : Ident) {u : Tree} {v : α} (huv : E u v) :
    TrieRel E (GebBoot.«Trie.putNew» (nameTree x) u t) (V ++ [(x, v)]) := by
  intro s
  rw [putNew_eq]
  have hx := h x
  revert hx
  cases hl : V.lookup x with
  | none =>
    intro hx
    rw [hx, isSome_encOpt, ite_ofBool, Option.isSome_none,
      ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), find_put,
      lookup_append_single V x s v hl]
    by_cases hs : s = x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (congrArg nameTree hs)),
        ite_eq_left_of_eq_true _ _ (eq_true hs)]
      exact ⟨u, rfl, huv⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun e ↦ hs (nameTree_injective e)),
        ite_eq_right_of_eq_false _ _ (eq_false hs)]
      exact h s
  | some w =>
    rintro ⟨u', hu', _⟩
    rw [hu', isSome_encOpt, ite_ofBool, Option.isSome_some,
      ite_eq_left_of_eq_true _ _ (eq_true rfl),
      lookup_append_of_isSome V x s v (by rw [hl]; rfl)]
    exact h s

/-- An entry of the registry of modules written in Geb holds a module of Lean's: a module
without parameters as a node labelled 0 over the node of its exports, a module with parameters
as a node labelled 1 over the nodes of its parameters, its exports and its forms, the names
visible where it is declared and the node of its shape, and an interface as a node labelled 2
over the node of its entries. -/
def ModRel (t : Tree) : ModDef → Prop
  | .plain ex => t = Const.node (leaf 0) [mk 0 (ex.map pairTree)]
  | .template params shape exports forms scope =>
    Const.label t = leaf 1 ∧ Const.children (Const.child t (leaf 0)) = params.map sexpTree ∧
      Const.children (Const.child t (leaf 1)) = exports.map nameTree ∧
      Const.children (Const.child t (leaf 2)) = forms.map sexpTree ∧
      VisRel (Const.child t (leaf 3)) scope ∧
      Const.children (Const.child t (leaf 4)) = shape.map shTree ∧
      (∀ x ∈ params, Plain x) ∧ ∀ x ∈ forms, Plain x
  | .iface entries =>
    t = Const.node (leaf 2) [Const.node (leaf 0) (entries.map sexpTree)] ∧ ∀ x ∈ entries, Plain x

/-- The registry of modules written in Geb holds Lean's. -/
def RegRel : Tree → List (Ident × ModDef) → Prop := TrieRel ModRel

/-- The interfaces of a registry written in Geb that holds Lean's are Lean's. -/
theorem ifaceRel_of_regRel {reg : Tree} {R : List (Ident × ModDef)} (h : RegRel reg R) :
    IfaceRel reg R := by
  intro is
  have hi := h is
  revert hi
  cases R.lookup is with
  | none => exact Or.inl
  | some d =>
    cases d with
    | plain ex =>
      rintro ⟨u, hu, rfl⟩
      exact Or.inr ⟨_, hu, by change (leaf 0).label ≠ 2; rw [label_leaf]; decide⟩
    | template params shape exports forms scope =>
      rintro ⟨u, hu, hl, -⟩
      refine Or.inr ⟨u, hu, fun h2 ↦ ?_⟩
      rw [Const.label, h2] at hl
      exact absurd (congrArg RoseTree.label hl) (by decide)
    | iface entries =>
      rintro ⟨u, hu, rfl, hent⟩
      exact ⟨hu, hent⟩

/-! ## Exports -/

/-- The state of the declarations with type parameters holds a state's with the same names
declared with type parameters, declarations, instances, type abbreviations and opacity. -/
theorem pxRel_withState {px : Tree} {st st' : ElabState} (h : PxRel px st)
    (hp : st'.polys = st.polys) (hd : st'.decls = st.decls) (hi : st'.insts = st.insts)
    (ha : st'.abbrs = st.abbrs) (hg : st'.generic = st.generic) : PxRel px st' :=
  ⟨hp ▸ h.polys, hd ▸ h.decls, hi ▸ h.insts, ha ▸ h.abbrs, hg ▸ h.generic⟩

theorem kwExport_eq : GebBoot.«Modules.kwExport» = nameTree "export".toList := rfl

/-- The names among forms written in Geb are those among them. -/
theorem atomNames_eq (rest : List SExp) :
    GebBoot.«Modules.atomNames» (rest.map sexpTree) = (rest.filterMap (·.label)).map nameTree := by
  change Const.foldr _ _ _ = _
  rw [Const.foldr]
  refine List.rec rfl (fun x xs ih ↦ ?_) rest
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, x = RoseTree.node a cs :=
    ⟨x.label, x.children, (RoseTree.node_label_children x).symm⟩
  rw [List.map_cons, List.foldr_cons, ih, List.filterMap_cons, RoseTree.label_node]
  rw [isAtom_sexpTree, RoseTree.label_node, ite_ofBool]
  cases a with
  | none => rfl
  | some n =>
    simp only [Option.isSome_some, ↓reduceIte, List.map_cons]
    rw [nameOf_node]

theorem label_sexpTree_slist (cs : List SExp) : Const.label (sexpTree (slist cs)) = leaf 2 := by
  rw [sexpTree_slist]
  rfl

/-- The elaboration of an export, which records the names it lists. -/
theorem elabStep_export (rec : ElabK) (pre : Ident) (st : ElabState) (kw : SExp)
    (rest : List SExp) (hkw : isKw kw "export" = true) :
    elabStep rec pre st (slist (kw :: rest)) =
      pure { st with exports := st.exports ++ rest.filterMap (·.label) } := by
  unfold elabStep slist
  simp only [RoseTree.label_node, RoseTree.children_node, hkw, ↓reduceIte]

/-- The elaboration of an export written in Geb mirrors Lean's. -/
theorem elabExport_mirrors {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {s : ModSt} {st : ElabState} (h : StRel RR MR s st)
    (grec : Tree → ModSt → Tree → ModSt) (lrec : ElabK) (pre : Ident) (kw : SExp)
    (rest : List SExp) (hkw : isKw kw "export" = true) :
    Mirrors (StRel RR MR)
      (GebBoot.«Modules.elabStep» grec (nameTree pre) s (sexpTree (slist (kw :: rest))))
      (elabStep lrec pre st (slist (kw :: rest))) := by
  rw [elabStep_export lrec pre st kw rest hkw]
  unfold GebBoot.«Modules.elabStep»
  simp only [h.ok, label_sexpTree_slist, children_slist, isList_sexpTree, label_slist, at_eq,
    eq_ofBool, nonEmpty_eq, label_leaf, List.map_cons, List.isEmpty_cons,
    List.getD_cons_zero, kwExport_eq, named_eq, hkw, drop_eq, List.drop_succ_cons,
    List.drop_zero, atomNames_eq, append_eq, Option.isNone_none, ne_eq, one_ne_zero,
    not_false_eq_true, ↓reduceIte, Nat.reduceBEq, Bool.not_false,
    FreeTopos.Agreement.Base.ofBool_false, FreeTopos.Agreement.Base.ofBool_true,
    not_true_eq_false]
  exact ⟨rfl, rfl, h.vis, h.out, h.reg, by rw [h.ex, List.map_append]; rfl, h.mem, h.mods,
    pxRel_withState h.px rfl rfl rfl rfl rfl⟩

/-! ## Imports of modules without parameters -/

theorem kwImport_eq : GebBoot.«Modules.kwImport» = nameTree "import".toList := rfl

/-- The elaboration of the import of a module with parameters, as
{name}`Geb.Kernel.elabStep` writes it. -/
def importTemplate (rec : ElabK) (pre : Ident) (st : ElabState) (p : Ident) (args : List SExp)
    (as? : Option Ident) (params : List SExp) (shape : Shape) (exports : List Ident)
    (forms : List SExp) (scope : Visible) : Elab ElabState := do
  if shape.length != args.length then
    throw s!"the import of {String.ofList p} supplies {args.length} of its \
      {shape.length} parameters"
  let args ← telescopeArgs shape args
  let inst := pre ++ '/' :: (as?.getD p)
  let st2 ← instantiate rec st params exports forms scope inst args
  let ex ← exportsOf st2
  let found := slist (atom inst :: atom p :: certificates st.vis params args)
  declareAll { st2 with
    vis := st.vis
    exports := st.exports
    members := st.members ++ [.sub inst]
    mods := st2.mods ++ [⟨inst, st2.members, ex⟩]
    instances := if st.generic then st2.instances else st2.instances ++ [found] }
    (importAs as? ex)

/-- The elaboration of an import, by the module it names. -/
theorem elabStep_import (rec : ElabK) (pre : Ident) (st : ElabState) (kw : SExp)
    (rest : List SExp) (hx : isKw kw "export" = false) (hi : isKw kw "import" = true) :
    elabStep rec pre st (slist (kw :: rest)) = (do
      let (p, args, as?) ← need (importSpec (slist (kw :: rest))) "an import is not well formed"
      match ← need (st.reg.lookup p) s!"the module {String.ofList p} is not declared" with
      | .plain exports =>
        if args.isEmpty then declareAll st (importAs as? exports)
        else throw s!"the module {String.ofList p} takes no parameters"
      | .iface _ => throw s!"{String.ofList p} is an interface"
      | .template params shape exports forms scope =>
        importTemplate rec pre st p args as? params shape exports forms scope) := by
  unfold elabStep
  rw [show slist (kw :: rest) = RoseTree.node none (kw :: rest) from rfl]
  simp only [RoseTree.label_node, RoseTree.children_node, hx, hi, Bool.false_eq_true,
    ↓reduceIte]
  rfl

/-- The elaboration of an import written in Geb mirrors Lean's, where the import names no
module with parameters. -/
theorem elabImport_mirrors {MR : List Tree → List ModNode → Prop} {s : ModSt} {st : ElabState}
    (h : StRel RegRel MR s st) (grec : Tree → ModSt → Tree → ModSt) (lrec : ElabK)
    (pre : Ident) (kw : SExp) (rest : List SExp) (hkw : Plain kw) (hrest : ∀ c ∈ rest, Plain c)
    (hx : isKw kw "export" = false) (hi : isKw kw "import" = true)
    (hnt : ∀ spec, importSpec (slist (kw :: rest)) = some spec →
      ∀ params shape exports forms scope,
        st.reg.lookup spec.1 ≠ some (.template params shape exports forms scope)) :
    Mirrors (StRel RegRel MR)
      (GebBoot.«Modules.elabStep» grec (nameTree pre) s (sexpTree (slist (kw :: rest))))
      (elabStep lrec pre st (slist (kw :: rest))) := by
  have hcs : ∀ c ∈ kw :: rest, Plain c := fun c hc ↦ by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hkw
    · exact hrest c hc
  rw [elabStep_import lrec pre st kw rest hx hi]
  unfold GebBoot.«Modules.elabStep»
  simp only [h.ok, label_sexpTree_slist, children_slist, isList_sexpTree, label_slist, at_eq,
    eq_ofBool, nonEmpty_eq, label_leaf, List.map_cons, List.isEmpty_cons,
    List.getD_cons_zero, kwExport_eq, kwImport_eq, named_eq, hx, hi,
    importSpec_eq (kw :: rest) hcs, Option.isNone_none, ne_eq, one_ne_zero, not_false_eq_true,
    ↓reduceIte, Nat.reduceBEq, Bool.not_false, FreeTopos.Agreement.Base.ofBool_false,
    FreeTopos.Agreement.Base.ofBool_true, not_true_eq_false]
  cases hsp : importSpec (slist (kw :: rest)) with
  | none => rfl
  | some spec =>
    obtain ⟨p, args, as?⟩ := spec
    have hnt' := hnt _ hsp
    simp only [Option.map_some, isSome_encOpt, Option.isSome_some, get_encOpt, specTree,
      FreeTopos.Agreement.Base.ofBool_true, label_leaf, one_ne_zero, not_false_eq_true,
      ↓reduceIte, TrieMirror.child_eq, FreeTopos.Agreement.Base.node_leaf,
      RoseTree.children_node, List.getD_cons_zero, List.getD_cons_succ, Const.children]
    have hr := h.reg p
    simp only [need, pure_bind]
    revert hr hnt'
    cases st.reg.lookup p with
    | none =>
      intro _ hr
      simp only [hr, isSome_encOpt, Option.isSome_none, FreeTopos.Agreement.Base.ofBool_false,
        label_leaf, not_true_eq_false, ↓reduceIte]
      rfl
    | some d =>
      cases d with
      | plain ex =>
        rintro _ ⟨u, hu, rfl⟩
        simp only [hu, isSome_encOpt, get_encOpt, Option.isSome_some,
          FreeTopos.Agreement.Base.ofBool_true, label_leaf, one_ne_zero, not_false_eq_true,
          ↓reduceIte, Const.label, FreeTopos.Agreement.Base.node_leaf, RoseTree.label_node,
          eq_ofBool, beq_self_eq_true, RoseTree.children_node, List.getD_cons_zero,
          List.isEmpty_map]
        cases args with
        | cons a args =>
          simp only [List.isEmpty_cons, Bool.not_false, FreeTopos.Agreement.Base.ofBool_true,
            label_leaf, one_ne_zero, not_false_eq_true, ↓reduceIte]
          rfl
        | nil =>
          simp only [List.isEmpty_nil, Bool.not_true, FreeTopos.Agreement.Base.ofBool_false,
            label_leaf, not_true_eq_false, ↓reduceIte, importAs_eq]
          exact declareAll_mirrors _ h
      | iface entries =>
        rintro _ ⟨u, hu, rfl, _⟩
        simp only [hu, isSome_encOpt, get_encOpt, Option.isSome_some,
          FreeTopos.Agreement.Base.ofBool_true, label_leaf, one_ne_zero, not_false_eq_true,
          ↓reduceIte, Const.label, FreeTopos.Agreement.Base.node_leaf, RoseTree.label_node,
          eq_ofBool, Nat.reduceBEq, FreeTopos.Agreement.Base.ofBool_false, not_true_eq_false,
          beq_self_eq_true]
        rfl
      | template params shape exports forms scope =>
        intro hnt'
        exact absurd rfl (hnt' params shape exports forms scope)

/-! ## The forms of interfaces -/

/-- The renaming of atoms keeps the domain {lit}`Plain`, where no name it gives begins with the
character of code 1. -/
theorem plain_substAtoms (σ : List (Ident × Ident))
    (hσ : ∀ p ∈ σ, ∀ c ∈ p.2.head?, c.toNat ≠ 1) :
    ∀ e : SExp, Plain e → Plain (substAtoms σ e) :=
  RoseTree.ind fun a cs ih he ↦ by
    rw [plain_node] at he
    unfold substAtoms
    rw [RoseTree.elim_node]
    cases a with
    | some s =>
      obtain rfl := (he.1 s rfl).1
      rw [List.map_nil]
      change Plain (RoseTree.node (some ((σ.lookup s).getD s)) [])
      rw [plain_node]
      refine ⟨fun t ht ↦ ⟨rfl, ?_⟩, fun c hc ↦ nomatch hc⟩
      cases ht
      cases hl : σ.lookup s with
      | none => exact (he.1 s rfl).2
      | some v => exact hσ _ (mem_of_lookup σ s v hl)
    | none =>
      change Plain (RoseTree.node none _)
      rw [plain_node]
      refine And.intro (fun t ht ↦ ?_) (fun c hc ↦ ?_)
      · cases ht
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact ih c' hc' (he.2 c' hc')

/-- The name of a named telescope a parameter in the domain {lit}`Plain` names does not begin
with the character of code 1. -/
theorem teleSig_head {e : SExp} (he : Plain e) {ms is : Ident} (h : teleSig e = some (ms, is)) :
    ∀ c ∈ ms.head?, c.toNat ≠ 1 := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, e = RoseTree.node a cs :=
    ⟨e.label, e.children, (RoseTree.node_label_children e).symm⟩
  unfold teleSig at h
  rw [RoseTree.children_node] at h
  rw [plain_node] at he
  rcases cs with _ | ⟨x, _ | ⟨sig, _ | ⟨y, ys⟩⟩⟩
  · exact nomatch h
  · exact nomatch h
  · obtain ⟨b, ds, rfl⟩ : ∃ b ds, sig = RoseTree.node b ds :=
      ⟨sig.label, sig.children, (RoseTree.node_label_children sig).symm⟩
    have hsig := (plain_node _ _).mp (he.2 _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [RoseTree.label_node, RoseTree.children_node] at h
    rcases b with _ | b
    · rcases ds with _ | ⟨m, _ | ⟨i, _ | ⟨z, zs⟩⟩⟩
      · exact nomatch h
      · exact nomatch h
      · obtain ⟨bm, dm, rfl⟩ : ∃ b ds, m = RoseTree.node b ds :=
          ⟨m.label, m.children, (RoseTree.node_label_children m).symm⟩
        obtain ⟨bi, di, rfl⟩ : ∃ b ds, i = RoseTree.node b ds :=
          ⟨i.label, i.children, (RoseTree.node_label_children i).symm⟩
        simp only [RoseTree.label_node] at h
        rcases bm with _ | bm <;> rcases bi with _ | bi
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
          exact ((plain_node _ _).mp (hsig.2 _ List.mem_cons_self)).1 _ rfl |>.2
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

/-- The entries of a registry's interfaces are in the domain {lit}`Plain`. -/
def IfacesPlain (R : List (Ident × ModDef)) : Prop :=
  ∀ is entries, R.lookup is = some (.iface entries) → ∀ x ∈ entries, Plain x

theorem ifacesPlain_of_regRel {reg : Tree} {R : List (Ident × ModDef)} (h : RegRel reg R) :
    IfacesPlain R := by
  intro is entries hl
  have hi := h is
  rw [hl] at hi
  obtain ⟨_, _, _, hent⟩ := hi
  exact hent

/-- The forms one form expands to are in the domain {lit}`Plain`, where the form and the
registry's interfaces are. -/
theorem plain_teleStep {R : List (Ident × ModDef)} (hR : IfacesPlain R) {e : SExp} (he : Plain e)
    {x : List SExp × Shape} (h : teleStep R e = .ok x) : ∀ f ∈ x.1, Plain f := by
  cases hh : headedBy "parameter" e
  · unfold teleStep at h
    rw [hh] at h
    cases h
    intro f hf
    rw [List.mem_singleton.mp hf]
    exact he
  · rw [teleStep_sig R hh] at h
    revert h
    cases hs : teleSig e with
    | none =>
      intro h
      cases h
      intro f hf
      rw [List.mem_singleton.mp hf]
      exact he
    | some p =>
      obtain ⟨ms, is⟩ := p
      dsimp only
      have hms := teleSig_head he hs
      have hRi := hR is
      revert hRi
      cases R.lookup is with
      | none => exact fun _ h ↦ nomatch h
      | some d =>
        cases d with
        | iface entries =>
          intro hent h
          cases h
          intro f hf
          obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
          refine plain_substAtoms _ (fun q hq ↦ ?_) f' (hent entries rfl f' hf')
          obtain ⟨y, -, rfl⟩ := List.mem_map.mp hq
          cases ms with
          | nil => exact fun c hc ↦ by cases hc; decide
          | cons c cs => exact hms
        | plain _ => exact fun _ h ↦ nomatch h
        | template _ _ _ _ _ => exact fun _ h ↦ nomatch h

/-- The forms the expansion of named telescopes gives are in the domain {lit}`Plain`, where
the forms and the registry's interfaces are. -/
theorem plain_expandTelescopes {R : List (Ident × ModDef)} (hR : IfacesPlain R)
    (forms : List SExp) (hforms : ∀ e ∈ forms, Plain e) {r : List SExp × Shape}
    (h : expandTelescopes R forms = .ok r) : ∀ f ∈ r.1, Plain f := by
  rw [expandTelescopes_eq] at h
  have key : ∀ forms : List SExp, (∀ e ∈ forms, Plain e) → ∀ rs,
      forms.mapM (teleStep R) = .ok rs → ∀ x ∈ rs, ∀ f ∈ x.1, Plain f := by
    intro forms
    refine List.rec (fun _ rs h ↦ ?_) (fun e es ih hf rs h ↦ ?_) forms
    · cases h
      exact fun _ hx ↦ nomatch hx
    · rw [List.mapM_cons] at h
      revert h
      cases hx : teleStep R e with
      | error _ => exact fun h ↦ nomatch h
      | ok x =>
        cases hxs : es.mapM (teleStep R) with
        | error _ => exact fun h ↦ nomatch h
        | ok xs =>
          intro h
          cases h
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact plain_teleStep hR (hf e List.mem_cons_self) hx
          · exact ih (fun e' he' ↦ hf e' (List.mem_cons_of_mem _ he')) xs hxs y hy
  revert h
  cases hm : forms.mapM (teleStep R) with
  | error _ => exact fun h ↦ nomatch h
  | ok rs =>
    intro h
    cases h
    intro f hf
    obtain ⟨l, hl, hfl⟩ := List.mem_flatten.mp hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    exact key forms hforms rs hm x hx f hfl

/-! ## Interfaces -/

theorem kwModule_eq : GebBoot.«Modules.kwModule» = nameTree "module".toList := rfl

theorem kwInterface_eq : GebBoot.«Modules.kwInterface» = nameTree "interface".toList := rfl

/-- The elaboration of an interface, which records its entries with their named telescopes
expanded. -/
theorem elabStep_interface (rec : ElabK) (pre : Ident) (st : ElabState) (kw : SExp)
    (rest : List SExp) (hx : isKw kw "export" = false) (hi : isKw kw "import" = false)
    (hm : isKw kw "module" = false) (hI : isKw kw "interface" = true) :
    elabStep rec pre st (slist (kw :: rest)) = match rest with
      | i :: entries => do
        let s ← need i.label "an interface is not named"
        unless entries.all fun x ↦ headedBy "parameter" x || headedBy "import" x do
          throw "an interface entry is neither a parameter nor an import"
        let (entries, _) ← expandTelescopes st.reg entries
        pure { st with reg := st.reg ++ [(qualify pre s, .iface entries)] }
      | [] => throw "an interface is not named" := by
  unfold elabStep
  rw [show slist (kw :: rest) = RoseTree.node none (kw :: rest) from rfl]
  simp only [RoseTree.label_node, RoseTree.children_node, hx, hi, hm, hI, Bool.false_eq_true,
    ↓reduceIte]
  rfl

/-- The test in Geb that an interface's entries are parameters and imports. -/
theorem entriesOk_eq (entries : List SExp) (hent : ∀ x ∈ entries, Plain x) :
    Const.foldr (fun x r ↦ GebBoot.«Prelude.and»
        (GebBoot.«Prelude.or» (GebBoot.«Modules.headed» GebBoot.«Modules.kwParameter» x)
          (GebBoot.«Modules.headed» (nameTree "import".toList) x)) r) (leaf 1)
        (entries.map sexpTree) =
      ofBool (entries.all fun x ↦ headedBy "parameter" x || headedBy "import" x) := by
  rw [Const.foldr]
  refine List.rec (fun _ ↦ rfl) (fun x xs ih hx ↦ ?_) entries hent
  have hp := hx x List.mem_cons_self
  rw [List.map_cons, List.foldr_cons, ih fun y hy ↦ hx y (List.mem_cons_of_mem _ hy),
    headedParam_eq x hp, headed_eq _ _ hp, or_ofBool, and_ofBool, List.all_cons]

/-- The elaboration of an interface written in Geb mirrors Lean's. -/
theorem elabInterface_mirrors {MR : List Tree → List ModNode → Prop} {s : ModSt}
    {st : ElabState} (h : StRel RegRel MR s st) (grec : Tree → ModSt → Tree → ModSt)
    (lrec : ElabK) (pre : Ident) (kw : SExp) (rest : List SExp) (hrest : ∀ c ∈ rest, Plain c)
    (hx : isKw kw "export" = false) (hi : isKw kw "import" = false)
    (hm : isKw kw "module" = false) (hI : isKw kw "interface" = true) :
    Mirrors (StRel RegRel MR)
      (GebBoot.«Modules.elabStep» grec (nameTree pre) s (sexpTree (slist (kw :: rest))))
      (elabStep lrec pre st (slist (kw :: rest))) := by
  rw [elabStep_interface lrec pre st kw rest hx hi hm hI]
  unfold GebBoot.«Modules.elabStep»
  simp only [h.ok, label_sexpTree_slist, children_slist, isList_sexpTree, label_slist, at_eq,
    eq_ofBool, nonEmpty_eq, label_leaf, List.map_cons, List.isEmpty_cons,
    List.getD_cons_zero, kwExport_eq, kwImport_eq, kwModule_eq, kwInterface_eq, named_eq, hx, hi,
    hm, hI, Option.isNone_none, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte,
    Nat.reduceBEq, Bool.not_false, FreeTopos.Agreement.Base.ofBool_false,
    FreeTopos.Agreement.Base.ofBool_true, not_true_eq_false]
  rcases rest with _ | ⟨i, entries⟩
  · rfl
  have hi' := hrest i List.mem_cons_self
  have hent : ∀ x ∈ entries, Plain x := fun x hx ↦ hrest x (List.mem_cons_of_mem _ hx)
  obtain ⟨b, ds, rfl⟩ : ∃ b ds, i = RoseTree.node b ds :=
    ⟨i.label, i.children, (RoseTree.node_label_children i).symm⟩
  simp only [List.map_cons, List.getD_cons_succ, List.getD_cons_zero, isAtom_sexpTree,
    RoseTree.label_node, drop_eq, List.drop_succ_cons, List.drop_zero,
    expandTelescopesG_eq _ _ (ifaceRel_of_regRel h.reg) entries hent, length_eq,
    List.length_cons, FreeTopos.Agreement.Base.lt_leaf, entriesOk_eq entries hent]
  simp only [List.length_map, show 1 < entries.length + 1 + 1 by omega, decide_true,
    FreeTopos.Agreement.Base.ofBool_true, label_leaf, one_ne_zero, not_false_eq_true,
    ↓reduceIte]
  cases b with
  | none => rfl
  | some n =>
    obtain rfl := (((plain_node _ _).mp hi').1 n rfl).1
    simp only [Option.isSome_some, and_ofBool, Bool.true_and, nameOf_node, qualify_eq, need,
      pure_bind]
    cases entries.all fun x ↦ headedBy "parameter" x || headedBy "import" x with
    | false => rfl
    | true =>
      simp only [FreeTopos.Agreement.Base.ofBool_true, label_leaf, one_ne_zero,
        not_false_eq_true, ↓reduceIte]
      have hpl : ∀ r, expandTelescopes st.reg entries = .ok r → ∀ f ∈ r.1, Plain f :=
        fun _ ↦ plain_expandTelescopes (ifacesPlain_of_regRel h.reg) entries hent
      revert hpl
      cases expandTelescopes st.reg entries with
      | error _ => exact fun _ ↦ rfl
      | ok r =>
        intro hpl
        refine ⟨rfl, rfl, h.vis, h.out, trieRel_putNew h.reg _ ⟨?_, hpl r rfl⟩, h.ex, h.mem, h.mods,
          pxRel_withState h.px rfl rfl rfl rfl rfl⟩
        change Const.node (leaf 2) [Const.child (xfTree r) (leaf 0)] = _
        rw [xfTree, child_node2_zero]

/-! ## Modules without parameters -/

/-- A module of the tree written in Geb: its path, its members and its exports. -/
def modTree (n : ModNode) : Tree :=
  Const.node (leaf 0) [nameTree n.path, Const.node (leaf 0) (n.members.map memTree),
    Const.node (leaf 0) (n.exports.map pairTree)]

/-- The modules elaborated written in Geb are Lean's, the latest first. -/
def ModsRel (t : List Tree) (ms : List ModNode) : Prop := t = (ms.map modTree).reverse

/-- A mirror of states that keeps a property of Lean's states. -/
theorem mirrors_and {α : Type} {R : ModSt → α → Prop} {Q : α → Prop} {s : ModSt} {r : Elab α}
    (h : Mirrors R s r) (hQ : ∀ a, r = .ok a → Q a) : Mirrors (fun s a ↦ R s a ∧ Q a) s r := by
  revert h hQ
  cases r with
  | error _ => exact fun h _ ↦ h
  | ok a => exact fun h hQ ↦ ⟨h.1, h.2, hQ a rfl⟩

/-- A left fold of steps written in Geb mirrors Lean's monadic fold of the steps they mirror,
where a step keeps a state failed. -/
theorem mirrors_foldl_fail {β γ : Type} (R : ModSt → ElabState → Prop) (enc : γ → β)
    (f : ModSt → β → ModSt) (g : ElabState → γ → Elab ElabState) (cs : List γ)
    (hok : ∀ s st, R s st → s.1 = leaf 1)
    (hstep : ∀ c ∈ cs, ∀ s st, R s st → Mirrors R (f s (enc c)) (g st c))
    (hfail : ∀ s b, s.1 = leaf 0 → (f s b).1 = leaf 0) :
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
    have : ∀ (bs : List β) (s' : ModSt), s'.1 = leaf 0 → (bs.foldl f s').1 = leaf 0 :=
      fun bs ↦ List.rec (fun _ h ↦ h) (fun b bs ihb s' h ↦ by
        rw [List.foldl_cons]
        exact ihb _ (hfail s' b h)) bs
    exact this _ _ hc
  | ok st' =>
    intro hc
    exact ih (fun c' hc' ↦ hs c' (List.mem_cons_of_mem _ hc')) _ st' hc.2

/-- The expansion of named telescopes keeps forms none of which is a parameter. -/
theorem expandTelescopes_noParam (R : List (Ident × ModDef)) (forms : List SExp)
    (hnp : ∀ f ∈ forms, headedBy "parameter" f = false) :
    expandTelescopes R forms = .ok (forms, []) := by
  rw [expandTelescopes_eq]
  have key : ∀ forms : List SExp, (∀ f ∈ forms, headedBy "parameter" f = false) →
      forms.mapM (teleStep R) = .ok (forms.map fun f ↦ ([f], [])) := by
    intro forms
    refine List.rec (fun _ ↦ rfl) (fun e es ih hf ↦ ?_) forms
    rw [List.mapM_cons, ih fun f hf' ↦ hf f (List.mem_cons_of_mem _ hf')]
    have he : teleStep R e = .ok ([e], []) := by
      unfold teleStep
      rw [hf e List.mem_cons_self]
      rfl
    rw [he]
    rfl
  rw [key forms hnp]
  change Except.ok (((forms.map fun f ↦ (([f] : List SExp), ([] : Shape))).map Prod.fst).flatten,
    ((forms.map fun f ↦ (([f] : List SExp), ([] : Shape))).map Prod.snd).flatten) = _
  rw [List.map_map, List.map_map]
  have hl : ∀ l : List SExp, (l.map fun x ↦ [x]).flatten = l ∧
      (l.map fun _ ↦ ([] : Shape)).flatten = [] :=
    fun l ↦ List.rec ⟨rfl, rfl⟩ (fun x l ih ↦ by
      rw [List.map_cons, List.map_cons, List.flatten_cons, List.flatten_cons, ih.1, ih.2]
      exact ⟨rfl, rfl⟩) l
  simp only [Function.comp_def]
  rw [(hl forms).1, (hl forms).2]

theorem ok_bind {α β : Type} (a : α) (f : α → Elab β) : (Except.ok a : Elab α) >>= f = f a :=
  rfl

/-- The elaboration of a module none of whose forms is a parameter: its forms elaborated in a
block of its own, and its exports declared under its name. -/
theorem elabStep_modulePlain (rec : ElabK) (pre : Ident) (st : ElabState) (kw : SExp) (n : Ident)
    (forms : List SExp) (hx : isKw kw "export" = false) (hi : isKw kw "import" = false)
    (hm : isKw kw "module" = true) (hnp : ∀ f ∈ forms, headedBy "parameter" f = false) :
    elabStep rec pre st (slist (kw :: atom n :: forms)) = (do
      let st1 ← forms.foldlM (rec (qualify pre n)) { st with exports := [], members := [] }
      let ex ← exportsOf st1
      declareAll { st1 with
        vis := st.vis
        reg := st1.reg ++ [(qualify pre n, .plain ex)]
        exports := st.exports
        members := st.members ++ [.sub (qualify pre n)]
        mods := st1.mods ++ [⟨qualify pre n, st1.members, ex⟩] } (importAs (some n) ex)) := by
  have hfilt : ∀ l : List SExp, (∀ f ∈ l, headedBy "parameter" f = false) →
      l.filter (fun e ↦ e.children.head?.any (isKw · "parameter")) = [] ∧
      l.filter (fun e ↦ !e.children.head?.any (isKw · "parameter")) = l :=
    fun l ↦ List.rec (fun _ ↦ ⟨rfl, rfl⟩) (fun x l ih hl ↦ by
      have hx : x.children.head?.any (isKw · "parameter") = false := hl x List.mem_cons_self
      obtain ⟨h1, h2⟩ := ih fun f hf ↦ hl f (List.mem_cons_of_mem _ hf)
      rw [List.filter_cons, List.filter_cons, hx, h1, h2]
      exact ⟨rfl, rfl⟩) l
  have hf : splitHead "parameter" forms = ([], forms) := by
    unfold splitHead
    rw [(hfilt forms hnp).1, (hfilt forms hnp).2]
  unfold elabStep
  rw [show slist (kw :: atom n :: forms) = RoseTree.node none (kw :: atom n :: forms) from rfl]
  simp only [RoseTree.label_node, RoseTree.children_node, hx, hi, hm, Bool.false_eq_true,
    ↓reduceIte, expandTelescopes_noParam _ forms hnp, label_atom, need, pure_bind, ok_bind, hf,
    List.isEmpty_nil]

theorem elabForms_eq (grec : Tree → ModSt → Tree → ModSt) (pre : Tree) (s : ModSt)
    (es : List Tree) :
    GebBoot.«Modules.elabForms» grec pre s es = es.foldl (fun s e ↦ grec pre s e) s := by
  rw [← foldr_cps]
  rfl

theorem resX_ok (r : List SExp × Shape) : resX (.ok r) = encOpt (some (xfTree r)) := rfl

/-- The forms headed by the keyword {lit}`parameter` written in Geb, among forms none of which
is a parameter. -/
theorem withHead_noParam (forms : List SExp) (hforms : ∀ f ∈ forms, Plain f)
    (hnp : ∀ f ∈ forms, headedBy "parameter" f = false) :
    GebBoot.«Modules.withHead» GebBoot.«Modules.kwParameter» (forms.map sexpTree) = [] := by
  change Const.foldr _ _ _ = _
  rw [Const.foldr]
  refine List.rec (fun _ _ ↦ rfl) (fun x xs ih hf hn ↦ ?_) forms hforms hnp
  rw [List.map_cons, List.foldr_cons, ih (fun y hy ↦ hf y (List.mem_cons_of_mem _ hy))
    (fun y hy ↦ hn y (List.mem_cons_of_mem _ hy))]
  rw [headedParam_eq x (hf x List.mem_cons_self), hn x List.mem_cons_self]
  rfl

/-- The elaboration of a module none of whose forms is a parameter written in Geb mirrors
Lean's, given elaborations of its forms that mirror each other and keep a property of Lean's
states that depends on the names declared with type parameters, their declarations and the type
abbreviations alone. -/
theorem elabModulePlain_mirrors {Q : ElabState → Prop}
    (hQ : ∀ st st', st'.polys = st.polys → st'.decls = st.decls → st'.abbrs = st.abbrs →
      Q st → Q st')
    {s : ModSt} {st : ElabState} (h : StRel RegRel ModsRel s st) (hq : Q st)
    (grec : Tree → ModSt → Tree → ModSt) (lrec : ElabK) (pre : Ident) (kw : SExp) (n : Ident)
    (forms : List SExp) (hforms : ∀ f ∈ forms, Plain f) (hx : isKw kw "export" = false)
    (hi : isKw kw "import" = false) (hm : isKw kw "module" = true)
    (hnp : ∀ f ∈ forms, headedBy "parameter" f = false)
    (hrec : ∀ f ∈ forms, ∀ s' st', StRel RegRel ModsRel s' st' → Q st' →
      Mirrors (fun s a ↦ StRel RegRel ModsRel s a ∧ Q a)
        (grec (nameTree (qualify pre n)) s' (sexpTree f)) (lrec (qualify pre n) st' f))
    (hfail : ∀ s' e, s'.1 = leaf 0 → (grec (nameTree (qualify pre n)) s' e).1 = leaf 0) :
    Mirrors (fun s a ↦ StRel RegRel ModsRel s a ∧ Q a)
      (GebBoot.«Modules.elabStep» grec (nameTree pre) s (sexpTree (slist (kw :: atom n :: forms))))
      (elabStep lrec pre st (slist (kw :: atom n :: forms))) := by
  rw [elabStep_modulePlain lrec pre st kw n forms hx hi hm hnp]
  unfold GebBoot.«Modules.elabStep»
  simp only [h.ok, label_sexpTree_slist, children_slist, isList_sexpTree, label_slist, at_eq,
    eq_ofBool, nonEmpty_eq, label_leaf, List.map_cons, List.isEmpty_cons,
    List.getD_cons_zero, kwExport_eq, kwImport_eq, kwModule_eq, named_eq, hx, hi,
    hm, Option.isNone_none, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte,
    Nat.reduceBEq, Bool.not_false, FreeTopos.Agreement.Base.ofBool_false,
    FreeTopos.Agreement.Base.ofBool_true, not_true_eq_false, List.getD_cons_succ,
    isAtom_sexpTree, label_atom, Option.isSome_some, nameOf_atom, qualify_eq, drop_eq,
    List.drop_succ_cons, List.drop_zero, length_eq, List.length_cons,
    FreeTopos.Agreement.Base.lt_leaf,
    expandTelescopesG_eq _ _ (ifaceRel_of_regRel h.reg) forms hforms,
    expandTelescopes_noParam _ forms hnp]
  simp only [resX_ok, isSome_encOpt, get_encOpt, Option.isSome_some, xfTree, child_node2_zero,
    Const.children, FreeTopos.Agreement.Base.node_leaf, RoseTree.children_node,
    FreeTopos.Agreement.Base.ofBool_true, label_leaf, one_ne_zero, not_false_eq_true,
    ↓reduceIte, not_true_eq_false, List.length_map, show 1 < forms.length + 1 + 1 by omega,
    decide_true, withHead_noParam forms hforms hnp, List.isEmpty_nil, Bool.not_true,
    FreeTopos.Agreement.Base.ofBool_false, elabForms_eq]
  have h0 : StRel RegRel ModsRel (GebBoot.«Modules.mkSt» (GebBoot.«Modules.stVis» s)
      (GebBoot.«Modules.stOut» s) (GebBoot.«Modules.stReg» s) [] [] (GebBoot.«Modules.stMods» s)
      (GebBoot.«Modules.stPx» s)) { st with exports := [], members := [] } :=
    ⟨rfl, h.vis, h.out, h.reg, rfl, rfl, h.mods, pxRel_withState h.px rfl rfl rfl rfl rfl⟩
  have hfold := mirrors_foldl_fail (fun s a ↦ StRel RegRel ModsRel s a ∧ Q a) sexpTree
    (fun s e ↦ grec (nameTree (qualify pre n)) s e) (fun st f ↦ lrec (qualify pre n) st f) forms
    (fun _ _ h ↦ h.1.ok) (fun f hf s' st' h' ↦ hrec f hf s' st' h'.1 h'.2) hfail _ _
    ⟨h0, hQ st _ rfl rfl rfl hq⟩
  revert hfold
  generalize (forms.map sexpTree).foldl (fun s e ↦ grec (nameTree (qualify pre n)) s e) _ = s1
  cases forms.foldlM (fun st f ↦ lrec (qualify pre n) st f) { st with exports := [], members := [] }
    with
  | error _ =>
    intro hfold
    change s1.1 = leaf 0 at hfold
    simp only [hfold, label_leaf, not_true_eq_false, ↓reduceIte]
    rfl
  | ok st1 =>
    rintro ⟨hs1, h1, hq1⟩
    rw [ok_bind]
    simp only [hs1, label_leaf, one_ne_zero, not_false_eq_true, ↓reduceIte, exportsOf_eq h1]
    unfold exportsTree
    cases exportsOf st1 with
    | error _ => rfl
    | ok ex =>
      simp only [isSome_encOpt, Option.isSome_some, FreeTopos.Agreement.Base.ofBool_true,
        label_leaf, one_ne_zero, not_false_eq_true, ↓reduceIte, get_encOpt]
      rw [ok_bind, show RoseTree.children (mk 0 (ex.map pairTree)) = ex.map pairTree from
        children_mk 0 _, some_eq, show some (nameTree n) = (some n).map nameTree from rfl,
        importAs_eq]
      have h2 : StRel RegRel ModsRel (GebBoot.«Modules.mkSt» (GebBoot.«Modules.stVis» s)
          (GebBoot.«Modules.stOut» s1)
          (GebBoot.«Trie.putNew» (nameTree (qualify pre n))
            (RoseTree.node 0 (GebBoot.«Prelude.single» (mk 0 (List.map pairTree ex))))
            (GebBoot.«Modules.stReg» s1))
          (GebBoot.«Modules.stEx» s)
          (GebBoot.«Modules.memberSub» (nameTree (qualify pre n)) :: GebBoot.«Modules.stMem» s)
          (GebBoot.«Modules.modNode» (nameTree (qualify pre n)) (GebBoot.«Modules.stMem» s1)
            (ex.map pairTree) :: GebBoot.«Modules.stMods» s1)
          (GebBoot.«Modules.stPx» s1))
          { st1 with
            vis := st.vis
            reg := st1.reg ++ [(qualify pre n, .plain ex)]
            exports := st.exports
            members := st.members ++ [.sub (qualify pre n)]
            mods := st1.mods ++ [⟨qualify pre n, st1.members, ex⟩] } := by
        refine ⟨rfl, h.vis, h1.out, trieRel_putNew h1.reg _ ?_, h.ex, ?_, ?_,
          pxRel_withState h1.px rfl rfl rfl rfl rfl⟩
        · change RoseTree.node 0 _ = Const.node (leaf 0) _
          rw [FreeTopos.Agreement.Base.node_leaf, single_eq]
        · change _ :: GebBoot.«Modules.stMem» s = ((st.members ++ _).map memTree).reverse
          rw [h.mem, List.map_append, List.reverse_append]
          rfl
        · change _ :: GebBoot.«Modules.stMods» s1 = ((st1.mods ++ _).map modTree).reverse
          rw [h1.mods, List.map_append, List.reverse_append, h1.mem]
          change Const.node (leaf 0) (nameTree (qualify pre n) ::
            Const.node (leaf 0) (GebBoot.«Prelude.reverse» _) ::
              GebBoot.«Prelude.single» (Const.node (leaf 0) _)) :: _ = _
          rw [reverse_eq, List.reverse_reverse, single_eq]
          rfl
      refine mirrors_and (declareAll_mirrors _ h2) fun st' hst' ↦ ?_
      obtain ⟨hp, hd, ha⟩ := declareAll_keeps _ hst'
      exact hQ st1 st' hp hd ha hq1

end GebTests.Prototypes.Kernel.StepMirror
