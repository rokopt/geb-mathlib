/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebTests.Prototypes.Kernel.ParamMirror

set_option doc.verso true

/-!
# The elaboration of imports and modules written in Geb

The elaboration of an import and of a module in the elaboration of modules written in Geb,
{lit}`bootstrap/modules.geb`, in the Lean the bootstrap compiler emits ({lit}`GebBoot`), agrees
with that of {name}`Geb.Kernel.elabStep` in {lit}`Geb/Prototypes/Kernel/Modules.lean`, given
elaborations of the forms of the modules they elaborate that mirror each other.

An import of a module with parameters records its instance unless the importer is elaborated at
opaque arguments: Lean reads that of the importer's state and Geb that of the instance's, which
agree because no elaboration changes it ({lit}`instantiate_generic`). Geb binds each of the
module's parameters and Lean each that an argument supplies, which agree because a module with
parameters is registered only where its instance at opaque arguments is elaborated, and then an
import supplies an argument for each of its parameters ({lit}`genericOf_within`).

## Main definitions

* {lit}`KeepsGeneric` — a step of an elaboration keeps whether the block is elaborated at
  opaque arguments.

## Main statements

* {lit}`instantiate_generic` — a template's instance keeps whether the block is elaborated at
  opaque arguments.
* {lit}`telescopeArgs_length` — an import's arguments with their named telescopes expanded are
  as many as its shape's arity.
* {lit}`genericOf_within` — a module with parameters whose instance at opaque arguments is
  elaborated has at most as many parameters as its shape's arity.
* {lit}`importTemplate_mirrors` — the import of a module with parameters mirrors Lean's.
* {lit}`elabImport_mirrors` — the elaboration of an import mirrors Lean's.
* {lit}`elabModuleTemplate_mirrors` — the elaboration of a module with parameters mirrors
  Lean's.
* {lit}`elabModule_mirrors` — the elaboration of a module mirrors Lean's.

## Tags

modules, parameters, imports, instances, templates, agreement, mirror
-/

@[expose] public section

namespace GebTests.Prototypes.Kernel.TemplateMirror

open Geb Geb.Kernel Document GebTests.Prototypes.Kernel.ModulesMirror
  GebTests.Prototypes.Kernel.SerializeMirror GebTests.Prototypes.Kernel.TrieMirror
  GebTests.Prototypes.Kernel.InstancesMirror GebTests.Prototypes.Kernel.StateMirror
  GebTests.Prototypes.Kernel.DeclMirror GebTests.Prototypes.Kernel.ImportMirror
  GebTests.Prototypes.Kernel.StepMirror GebTests.Prototypes.Kernel.ParamMirror
open Geb.Kernel.ModulesTests (sexpTree)
open Geb.FreeTopos.Internal.Encode (encOpt)

/-! ## Monadic folds -/

/-- A bind that succeeds succeeds at each of its steps. -/
theorem bind_ok {α β : Type} {x : Elab α} {k : α → Elab β} {b : β} (h : (x >>= k) = .ok b) :
    ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | error e => exact nomatch h
  | ok a => exact ⟨a, rfl, h⟩

/-- An invariant of a state holds after a monadic left fold whose every step keeps it. -/
theorem foldlM_inv {α β : Type} {g : β → α → Elab β} (P : β → Prop)
    (hg : ∀ b a c, g b a = .ok c → P b → P c) :
    ∀ (l : List α) (b b' : β), l.foldlM g b = .ok b' → P b → P b' := by
  intro l
  refine List.rec (fun b b' h hb ↦ ?_) (fun a l ih b b' h hb ↦ ?_) l
  · cases h
    exact hb
  · rw [List.foldlM_cons] at h
    obtain ⟨c, hc, h⟩ := bind_ok h
    exact ih c b' h (hg b a c hc hb)

/-- Each step of a monadic fold that succeeds succeeds from some state. -/
theorem foldlM_ok_mem {α β : Type} {g : β → α → Elab β} :
    ∀ (l : List α) (b b' : β), l.foldlM g b = .ok b' → ∀ a ∈ l, ∃ c c', g c a = .ok c' := by
  intro l
  refine List.rec (fun _ _ _ a ha ↦ absurd ha List.not_mem_nil)
    (fun x l ih b b' h a ha ↦ ?_) l
  rw [List.foldlM_cons] at h
  obtain ⟨c, hc, h⟩ := bind_ok h
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨b, c, hc⟩
  · exact ih c b' h a ha

/-! ## Elaboration at opaque arguments -/

/-- A step of an elaboration keeps whether the block is elaborated at opaque arguments. -/
def KeepsGeneric {α : Type} (g : ElabState → α → Elab ElabState) : Prop :=
  ∀ st a st', g st a = .ok st' → st'.generic = st.generic

/-- A monadic fold of steps that keep whether the block is elaborated at opaque arguments keeps
it. -/
theorem foldlM_generic {α : Type} {g : ElabState → α → Elab ElabState} (hg : KeepsGeneric g)
    {l : List α} {st st' : ElabState} (h : l.foldlM g st = .ok st') : st'.generic = st.generic :=
  foldlM_inv (fun b ↦ b.generic = st.generic) (fun b a c hc hb ↦ (hg b a c hc).trans hb) l st st'
    h rfl

/-- The declaration of a name keeps whether the block is elaborated at opaque arguments. -/
theorem declare_generic {st st' : ElabState} {x fl : Ident} (h : declare st x fl = .ok st') :
    st'.generic = st.generic := by
  unfold declare at h
  split at h
  · cases h
  · cases h
    rfl

/-- The emission of a form keeps whether the block is elaborated at opaque arguments. -/
theorem emitForm_generic {lrec : ElabK} (hrec : ∀ pre, KeepsGeneric (lrec pre))
    {st st' : ElabState} {form : SExp} {mem : List Member}
    (h : emitForm lrec st form mem = .ok st') : st'.generic = st.generic := by
  unfold emitForm at h
  generalize nameUses st.abbrs form = p at h
  obtain ⟨f, uses⟩ := p
  obtain ⟨st1, h1, h2⟩ := bind_ok h
  cases h2
  change st1.generic = st.generic
  refine foldlM_generic (fun st u st'' hu ↦ ?_) h1
  obtain ⟨name, -, hu⟩ := bind_ok hu
  obtain ⟨d, -, hu⟩ := bind_ok hu
  dsimp only at hu
  by_cases hc : (d.params.length != u.children.length) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hu
    obtain ⟨_, he, -⟩ := bind_ok hu
    exact nomatch he
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hu
    by_cases hi : st.insts.contains (instName name u.children) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)] at hu
      cases hu
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)] at hu
      obtain ⟨st2, he, hu⟩ := bind_ok hu
      cases hu
      exact hrec [] st u st2 he

/-- The binding of a parameter keeps whether the block is elaborated at opaque arguments. -/
theorem bindParam_generic {lrec : ElabK} (hrec : ∀ pre, KeepsGeneric (lrec pre))
    {inst : Ident} {I : Visible} {st st' : ElabState} {p arg : SExp}
    (h : bindParam lrec inst I st p arg = .ok st') : st'.generic = st.generic := by
  unfold bindParam at h
  dsimp only at h
  split at h
  · split at h
    · obtain ⟨hs, -, h⟩ := bind_ok h
      split at h
      · obtain ⟨_, he, -⟩ := bind_ok h
        exact nomatch he
      · obtain ⟨c, -, h⟩ := bind_ok h
        exact declare_generic h
    · obtain ⟨st1, h1, h⟩ := bind_ok h
      exact (emitForm_generic hrec h).trans (declare_generic h1)
    · obtain ⟨x, -, h⟩ := bind_ok h
      split at h
      · obtain ⟨_, he, -⟩ := bind_ok h
        exact nomatch he
      · obtain ⟨st1, h1, h⟩ := bind_ok h
        exact (emitForm_generic hrec h).trans (declare_generic h1)
    · exact nomatch h
  · exact nomatch h

/-- A template's instance keeps whether the block is elaborated at opaque arguments. -/
theorem instantiate_generic {lrec : ElabK} (hrec : ∀ pre, KeepsGeneric (lrec pre))
    {st st' : ElabState} {params : List SExp} {exports : List Ident} {forms : List SExp}
    {scope : Visible} {inst : Ident} {args : List SExp}
    (h : instantiate lrec st params exports forms scope inst args = .ok st') :
    st'.generic = st.generic := by
  unfold instantiate at h
  obtain ⟨st1, h1, h⟩ := bind_ok h
  refine (foldlM_generic (hrec inst) h).trans ((foldlM_generic ?_ h1).trans rfl)
  intro acc q st'' hq
  exact bindParam_generic hrec hq

/-! ## Certificates supplied by names -/

/-- A certificate parameter bound by {name}`Geb.Kernel.bindParam` has a name as its argument. -/
theorem bindParam_cert_arg {lrec : ElabK} {inst : Ident} {I : Visible} {st st' : ElabState}
    {p arg sig : SExp} (h : bindParam lrec inst I st p arg = .ok st') (hsig : sig ∈ p.children[1]?)
    (hl : sig.label = none) (hn : sig.children.length = 2) : arg.label.isSome := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, p = RoseTree.node a cs :=
    ⟨_, _, (RoseTree.node_label_children p).symm⟩
  obtain ⟨b, ds, rfl⟩ : ∃ b ds, sig = RoseTree.node b ds :=
    ⟨_, _, (RoseTree.node_label_children sig).symm⟩
  rw [RoseTree.label_node] at hl
  rw [RoseTree.children_node] at hn
  subst hl
  rcases ds with _ | ⟨x, _ | ⟨P, _ | ⟨_, _⟩⟩⟩
  · exact nomatch hn
  · exact nomatch hn
  · rcases cs with _ | ⟨p0, _ | ⟨sig', _ | ⟨_, _⟩⟩⟩
    · exact nomatch hsig
    · exact nomatch hsig
    · rw [RoseTree.children_node] at hsig
      cases hsig
      unfold bindParam at h
      simp only [RoseTree.children_node, RoseTree.label_node] at h
      obtain ⟨_, -, h⟩ := bind_ok h
      split at h
      · obtain ⟨_, he, -⟩ := bind_ok h
        exact nomatch he
      · obtain ⟨c, hc, -⟩ := bind_ok h
        cases harg : arg.label with
        | none =>
          rw [harg] at hc
          exact nomatch hc
        | some _ => rfl
    · unfold bindParam at h
      rw [RoseTree.children_node] at h
      exact nomatch h
  · exact nomatch hn

/-- The certificate parameters of a template instantiated by {name}`Geb.Kernel.instantiate`
have names as their arguments. -/
theorem instantiate_cert_args {lrec : ElabK} {st st' : ElabState} {params : List SExp}
    {exports : List Ident} {forms : List SExp} {scope : Visible} {inst : Ident}
    {args : List SExp} (h : instantiate lrec st params exports forms scope inst args = .ok st') :
    ∀ q ∈ params.zip args, ∀ sig ∈ q.1.children[1]?, sig.label = none →
      sig.children.length = 2 → q.2.label.isSome := by
  unfold instantiate at h
  obtain ⟨st1, h1, -⟩ := bind_ok h
  intro q hq sig hsig hl hn
  obtain ⟨c, c', hc⟩ := foldlM_ok_mem _ _ _ h1 q hq
  exact bindParam_cert_arg hc hsig hl hn

/-! ## The arguments of named telescopes -/

/-- The results of a monadic map each come from an element. -/
theorem mapM_ok_mem {α β : Type} {f : α → Elab β} :
    ∀ (l : List α) (r : List β), l.mapM f = .ok r → ∀ y ∈ r, ∃ x ∈ l, f x = .ok y := by
  intro l
  refine List.rec (fun r h y hy ↦ ?_) (fun a l ih r h y hy ↦ ?_) l
  · cases h
    exact absurd hy List.not_mem_nil
  · rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_ok h
    obtain ⟨bs, hbs, h⟩ := bind_ok h
    cases h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, List.mem_cons_self, hb⟩
    · obtain ⟨x, hx, hfx⟩ := ih bs hbs y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

/-- The arguments of named telescopes read from arguments as the reader writes them are as the
reader writes them. -/
theorem plain_telescopeArgs {shape : Shape} {args targs : List SExp}
    (hargs : ∀ a ∈ args, Plain a) (h : telescopeArgs shape args = .ok targs) :
    ∀ a ∈ targs, Plain a := by
  unfold telescopeArgs at h
  generalize hm : List.mapM (m := Elab) (β := List SExp) _ (shape.zip args) = m at h
  cases m with
  | error e => exact nomatch h
  | ok r =>
    cases h
    intro a ha
    obtain ⟨y, hy, hay⟩ := List.mem_flatten.mp ha
    obtain ⟨⟨sh, b⟩, hq, hf⟩ := mapM_ok_mem _ _ hm y hy
    have hb := hargs b (List.of_mem_zip hq).2
    cases sh with
    | none =>
      cases hf
      rw [List.mem_singleton.mp hay]
      exact hb
    | some names =>
      dsimp only at hf
      cases hl : b.label with
      | some n =>
        simp only [hl] at hf
        cases hf
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp hay
        exact (plain_node _ _).mpr ⟨fun _ _ ↦ rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
      | none =>
        simp only [hl] at hf
        split at hf
        · cases hf
          exact plain_child hb hay
        · exact nomatch hf

/-! ## The arguments an import supplies -/

/-- The flattened results of a monadic map have the summed lengths of its steps. -/
theorem mapM_flatten_length {α β : Type} {f : α → Elab (List β)} (g : α → ℕ)
    (hf : ∀ x r, f x = .ok r → r.length = g x) :
    ∀ (l : List α) (ys : List (List β)), l.mapM f = .ok ys → ys.flatten.length = (l.map g).sum := by
  intro l
  refine List.rec (fun ys h ↦ ?_) (fun x l ih ys h ↦ ?_) l
  · cases h
    rfl
  · rw [List.mapM_cons] at h
    obtain ⟨r, hr, h⟩ := bind_ok h
    obtain ⟨rs, hrs, h⟩ := bind_ok h
    cases h
    rw [List.flatten_cons, List.length_append, hf x r hr, ih rs hrs, List.map_cons,
      List.sum_cons]

/-- An import's arguments with its named telescopes expanded are as many as its shape's arity. -/
theorem telescopeArgs_length {shape : Shape} {args targs : List SExp}
    (hl : shape.length = args.length) (h : telescopeArgs shape args = .ok targs) :
    targs.length = shapeArity shape := by
  unfold telescopeArgs at h
  generalize hm : List.mapM (m := Elab) (β := List SExp) _ (shape.zip args) = m at h
  cases m with
  | error e => exact nomatch h
  | ok r =>
    cases h
    rw [mapM_flatten_length (fun q ↦ q.1.elim 1 List.length) (fun q r hq ↦ ?_) _ r hm,
      shapeArity]
    · conv_rhs => rw [← List.map_fst_zip (Nat.le_of_eq hl), List.map_map]
      rfl
    obtain ⟨sh, b⟩ := q
    cases sh with
    | none =>
      cases hq
      rfl
    | some names =>
      dsimp only at hq
      cases hb : b.label with
      | some n =>
        simp only [hb] at hq
        cases hq
        exact List.length_map _
      | none =>
        simp only [hb] at hq
        split at hq
        · cases hq
          exact beq_iff_eq.mp (by assumption)
        · exact nomatch hq

/-- A parameter {name}`Geb.Kernel.bindParam` binds has a name. -/
theorem bindParam_named {lrec : ElabK} {inst : Ident} {I : Visible} {st st' : ElabState}
    {p arg : SExp} (h : bindParam lrec inst I st p arg = .ok st') : (paramName? p).isSome := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, p = RoseTree.node a cs :=
    ⟨_, _, (RoseTree.node_label_children p).symm⟩
  unfold bindParam at h
  rw [RoseTree.children_node] at h
  rcases cs with _ | ⟨p0, _ | ⟨sig, _ | ⟨c3, cs⟩⟩⟩
  · exact nomatch h
  · exact nomatch h
  · obtain ⟨b, ds, rfl⟩ : ∃ b ds, sig = RoseTree.node b ds :=
      ⟨_, _, (RoseTree.node_label_children sig).symm⟩
    rcases b with _ | b
    · rcases ds with _ | ⟨x, _ | ⟨xs, _ | ⟨res, _ | ⟨c4, ds⟩⟩⟩⟩
      · exact nomatch h
      · exact nomatch h
      · cases hx : x.label with
        | none =>
          simp only [RoseTree.label_node, RoseTree.children_node, hx, need] at h
          exact nomatch h
        | some n =>
          simp only [paramName?, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.bind_eq_bind, Option.bind_some, RoseTree.label_node, RoseTree.children_node,
            List.head?_cons, hx, Option.isSome_some]
      · cases hx : x.label with
        | none =>
          simp only [RoseTree.label_node, RoseTree.children_node, hx, need] at h
          exact nomatch h
        | some n =>
          simp only [paramName?, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.bind_eq_bind, Option.bind_some, RoseTree.label_node, RoseTree.children_node,
            List.head?_cons, hx, Option.isSome_some]
      · simp only [RoseTree.label_node, RoseTree.children_node] at h
        exact nomatch h
    · simp only [paramName?, RoseTree.children_node, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.bind_eq_bind, Option.bind_some, RoseTree.label_node,
        Option.isSome_some]
  · exact nomatch h

/-- A template whose instance at opaque arguments is elaborated has named parameters. -/
theorem genericOf_named {lrec : ElabK} {st : ElabState} {params : List SExp}
    {exports : List Ident} {forms : List SExp} {scope : Visible} {path : Ident}
    {r : SExp × List (Ident × Ident)}
    (h : genericOf lrec st params exports forms scope path = .ok r) :
    ∀ p ∈ params, (paramName? p).isSome := by
  rw [genericOf_eq] at h
  obtain ⟨st1, -, h⟩ := bind_ok h
  obtain ⟨st2, h2, -⟩ := bind_ok h
  unfold instantiate at h2
  obtain ⟨st3, h3, -⟩ := bind_ok h2
  intro p hp
  obtain ⟨a, ha⟩ := mem_zip_of_mem (ys := params.zipIdx.map fun q ↦ genericArg q.1 q.2)
    (Nat.le_of_eq (by rw [List.length_map, List.length_zipIdx])) hp
  obtain ⟨c, c', hc⟩ := foldlM_ok_mem _ _ _ h3 _ ha
  exact bindParam_named hc

/-! ## The parameters of a module with named telescopes -/

/-- The renaming of atoms renames the children of a node. -/
theorem substAtoms_children (σ : List (Ident × Ident)) (e : SExp) :
    (substAtoms σ e).children = e.children.map (substAtoms σ) := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, e = RoseTree.node a cs :=
    ⟨_, _, (RoseTree.node_label_children e).symm⟩
  unfold substAtoms
  rw [RoseTree.elim_node]
  rcases cs with _ | ⟨c, cs⟩ <;> rcases a with _ | s <;>
    simp only [List.map_nil, List.map_cons, RoseTree.children_node, atom]

/-- The renaming of atoms keeps whether an S-expression is an atom. -/
theorem substAtoms_label_isSome (σ : List (Ident × Ident)) (e : SExp) :
    (substAtoms σ e).label.isSome = e.label.isSome := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, e = RoseTree.node a cs :=
    ⟨_, _, (RoseTree.node_label_children e).symm⟩
  unfold substAtoms
  rw [RoseTree.elim_node]
  rcases cs with _ | ⟨c, cs⟩ <;> rcases a with _ | s <;>
    simp only [List.map_nil, List.map_cons, RoseTree.label_node, atom, Option.isSome_some,
      Option.isSome_none]

/-- A renaming of atoms none of whose images is the keyword {lit}`parameter` writes that keyword
only where it was. -/
theorem isKw_substAtoms {σ : List (Ident × Ident)}
    (hσ : ∀ s v, σ.lookup s = some v → v ≠ "parameter".toList) {k : SExp}
    (h : isKw (substAtoms σ k) "parameter" = true) : isKw k "parameter" = true := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, k = RoseTree.node a cs :=
    ⟨_, _, (RoseTree.node_label_children k).symm⟩
  unfold substAtoms at h
  rw [RoseTree.elim_node] at h
  rcases a with _ | s
  · rcases cs with _ | ⟨c, cs⟩ <;>
      simp only [List.map_nil, List.map_cons, isKw, RoseTree.label_node, Option.any_none,
        Bool.false_eq_true] at h
  · rcases cs with _ | ⟨c, cs⟩
    · simp only [List.map_nil, isKw, atom, RoseTree.label_node, Option.any_some,
        decide_eq_true_eq] at h ⊢
      cases hl : σ.lookup s with
      | none =>
        rw [hl] at h
        exact h
      | some v =>
        rw [hl] at h
        exact absurd h (hσ s v hl)
    · exact h

/-- A renaming of atoms none of whose images is the keyword {lit}`parameter` heads a form with
it only where it did. -/
theorem headedBy_substAtoms {σ : List (Ident × Ident)}
    (hσ : ∀ s v, σ.lookup s = some v → v ≠ "parameter".toList) {e : SExp}
    (h : headedBy "parameter" (substAtoms σ e) = true) : headedBy "parameter" e = true := by
  unfold headedBy at h ⊢
  rw [substAtoms_children] at h
  rcases hc : e.children with _ | ⟨c, cs⟩
  · rw [hc] at h
    exact h
  · rw [hc, List.map_cons, List.head?_cons, Option.any_some] at h
    rw [List.head?_cons, Option.any_some]
    exact isKw_substAtoms hσ h

/-- The renaming of atoms keeps a parameter's name, where it has one. -/
theorem paramName_substAtoms (σ : List (Ident × Ident)) {p : SExp}
    (h : (paramName? (substAtoms σ p)).isSome = true) : (paramName? p).isSome = true := by
  unfold paramName? at h ⊢
  rw [substAtoms_children] at h
  rcases hc : p.children with _ | ⟨c0, _ | ⟨sig, cs⟩⟩
  · rw [hc] at h
    exact h
  · rw [hc] at h
    exact h
  · rw [hc] at h
    simp only [List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.bind_eq_bind, Option.bind_some] at h ⊢
    have hl := substAtoms_label_isSome σ sig
    cases hs : sig.label with
    | some n => rfl
    | none =>
      rw [hs, Option.isSome_none, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hl
      rw [hl, substAtoms_children] at h
      dsimp only at h ⊢
      rcases hd : sig.children with _ | ⟨x, xs⟩
      · rw [hd] at h
        exact h
      · rw [hd, List.map_cons, List.head?_cons, Option.bind_some] at h
        rw [List.head?_cons, Option.bind_some, ← substAtoms_label_isSome σ x]
        exact h

/-- The names a named telescope's parameters are written under are qualified, so none is the
keyword {lit}`parameter`. -/
theorem lookup_qualified (ms : Ident) :
    ∀ (names : List Ident) (s v : Ident),
      (names.map fun x ↦ (x, ms ++ '.' :: x)).lookup s = some v → v ≠ "parameter".toList := by
  intro names
  refine List.rec (fun s v h ↦ nomatch h) (fun x names ih s v h ↦ ?_) names
  rw [List.map_cons, List.lookup_cons] at h
  split at h
  · cases h
    intro heq
    have hd : '.' ∈ ms ++ '.' :: x := List.mem_append_right ms List.mem_cons_self
    rw [heq] at hd
    exact absurd hd (by decide)
  · exact ih s v h

/-- The parameters of an interface's entries renamed by a renaming none of whose images is the
keyword {lit}`parameter`, where each has a name, are at most the interface's named parameters. -/
theorem count_substAtoms {σ : List (Ident × Ident)}
    (hσ : ∀ s v, σ.lookup s = some v → v ≠ "parameter".toList) :
    ∀ entries : List SExp, (∀ y ∈ entries.map (substAtoms σ), headedBy "parameter" y = true →
      (paramName? y).isSome = true) →
      ((entries.map (substAtoms σ)).filter (headedBy "parameter")).length ≤
        (entries.filterMap fun x ↦
          if headedBy "parameter" x then paramName? x else none).length := by
  intro entries
  refine List.rec (fun _ ↦ Nat.le_refl 0) (fun x xs ih hn ↦ ?_) entries
  have ih' := ih fun y hy ↦ hn y (List.mem_cons_of_mem _ hy)
  rw [List.map_cons, List.filter_cons, List.filterMap_cons]
  by_cases hh : headedBy "parameter" (substAtoms σ x) = true
  · obtain ⟨n, hxn⟩ := Option.isSome_iff_exists.mp
      (paramName_substAtoms σ (hn _ List.mem_cons_self hh))
    simp only [hh, headedBy_substAtoms hσ hh, ↓reduceIte, hxn, List.length_cons]
    omega
  · simp only [hh, Bool.false_eq_true, ↓reduceIte]
    split
    · exact ih'
    · rw [List.length_cons]
      omega

/-- The parameters among forms whose parameters each have a name are at most a shape's arity. -/
def ParamsWithin (out : List SExp) (shape : Shape) : Prop :=
  (∀ p ∈ out, headedBy "parameter" p = true → (paramName? p).isSome = true) →
    (out.filter (headedBy "parameter")).length ≤ shapeArity shape

/-- Forms whose parameters are within a shape's arity, followed by others within another's, are
within the arity of the shapes joined. -/
theorem paramsWithin_append {o new : List SExp} {sh extra : Shape} (hb : ParamsWithin o sh)
    (hne : ParamsWithin new extra) : ParamsWithin (o ++ new) (sh ++ extra) := by
  intro hn
  rw [List.filter_append, List.length_append, shapeArity, List.map_append, List.sum_append]
  have h1 := hb fun p hp ↦ hn p (List.mem_append_left _ hp)
  have h2 := hne fun p hp ↦ hn p (List.mem_append_right _ hp)
  exact Nat.add_le_add h1 h2

/-- A module's forms with their named telescopes expanded, each parameter among them named, hold
at most as many parameters as their shape's arity. -/
theorem expandTelescopes_within {reg : List (Ident × ModDef)} {forms out : List SExp}
    {shape : Shape} (h : expandTelescopes reg forms = .ok (out, shape)) :
    ParamsWithin out shape := by
  unfold expandTelescopes at h
  refine foldlM_inv (fun b : List SExp × Shape ↦ ParamsWithin b.1 b.2) (fun b e c hc hb ↦ ?_)
    forms ([], []) (out, shape) h (fun _ ↦ Nat.le_refl 0)
  obtain ⟨o, sh⟩ := b
  dsimp only at hc hb
  repeat' split at hc
  · rename_i hnh
    cases hc
    have hw := paramsWithin_append (new := [e]) (extra := []) hb fun _ ↦ ?_
    · rwa [List.append_nil] at hw
    rw [Bool.not_eq_eq_eq_not, Bool.not_true] at hnh
    rw [List.filter_cons, hnh]
    exact Nat.le_refl 0
  · cases hc
    exact paramsWithin_append hb fun hn ↦ count_substAtoms (lookup_qualified _ _) _ hn
  · cases hc
  all_goals
    cases hc
    exact paramsWithin_append hb fun _ ↦ List.length_filter_le _ _

/-- A module with parameters whose instance at opaque arguments is elaborated has at most as
many parameters as an import of it supplies. -/
theorem genericOf_within {reg : List (Ident × ModDef)} {forms out : List SExp} {shape : Shape}
    (hx : expandTelescopes reg forms = .ok (out, shape)) {lrec : ElabK} {st : ElabState}
    {exports : List Ident} {body : List SExp} {scope : Visible} {path : Ident}
    {r : SExp × List (Ident × Ident)}
    (hg : genericOf lrec st (splitHead "parameter" out).1 exports body scope path = .ok r) :
    (splitHead "parameter" out).1.length ≤ shapeArity shape :=
  expandTelescopes_within hx fun p hp hh ↦ genericOf_named hg p (List.mem_filter.mpr ⟨hp, hh⟩)

/-! ## The import of a module with parameters -/

/-- Recording an instance written in Geb records it in Lean's state, unless the state is
elaborated at opaque arguments. -/
theorem withInstance_rel {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {s : ModSt} {st : ElabState} (h : StRel RR MR s st)
    (r : SExp) (b : Bool) (hb : st.generic = b) :
    StRel RR MR (GebBoot.«Modules.withInstance» s (sexpTree r))
      { st with instances := if b then st.instances else st.instances ++ [r] } := by
  unfold GebBoot.«Modules.withInstance»
  dsimp only
  have hg := h.px.generic
  rw [hb] at hg
  rw [hg]
  cases b with
  | true =>
    simp only [FreeTopos.Agreement.Base.ofBool_true, label_leaf, ne_eq, one_ne_zero,
      not_false_eq_true, ↓reduceIte]
    exact h
  | false =>
    simp only [FreeTopos.Agreement.Base.ofBool_false, label_leaf, ne_eq, not_true_eq_false,
      ↓reduceIte, Bool.false_eq_true]
    refine ⟨rfl, h.vis, h.out, h.reg, h.ex, h.mem, h.mods,
      ⟨h.px.polys, h.px.decls, h.px.insts, h.px.abbrs, by rw [hb]; rfl, ?_,
        h.px.bare⟩⟩
    change Const.node (leaf 0) (sexpTree r :: Const.children
      (GebBoot.«Modules.pxFound» (GebBoot.«Modules.stPx» s))) = _
    rw [h.px.found, List.map_append, List.reverse_append]
    simp only [FreeTopos.Agreement.Base.node_leaf, InstancesMirror.children_mk]
    rfl

/-- The record of an instance written in Geb is the instance's form. -/
theorem mkList_sexpTree (l : List SExp) :
    GebBoot.«Modules.mkList» (l.map sexpTree) = sexpTree (slist l) := by
  rw [sexpTree_slist]
  exact FreeTopos.Agreement.Base.node_leaf 2 _


/-- The import of a module with parameters written in Geb, from the importer's state, under a
prefix, with the module's entry of the registry, its path, the arguments and the name it is
imported as. -/
def gebImportTemplate (grec : Tree → ModSt → Tree → ModSt) (pre : Tree) (s : ModSt)
    (d p : Tree) (args : List Tree) (as : Tree) : ModSt :=
  let shape := Const.children (Const.child d (leaf 4))
  let targs := if (Const.eq (GebBoot.«Prelude.length» shape)
      (GebBoot.«Prelude.length» args)).label ≠ 0 then
    GebBoot.«Modules.telescopeArgs» shape args else GebBoot.«Prelude.none»
  if (GebBoot.«Prelude.isSome» targs).label ≠ 0 then
    let inst := GebBoot.«Modules.nameCat» pre (leaf 47)
      (if (GebBoot.«Prelude.isSome» as).label ≠ 0 then GebBoot.«Prelude.get» as else p)
    let s2 := GebBoot.«Modules.instantiate» grec s d inst
      (Const.children (GebBoot.«Prelude.get» targs))
    let ex := if s2.1.label ≠ 0 then GebBoot.«Modules.exportsOf» s2 else GebBoot.«Prelude.none»
    if (GebBoot.«Prelude.isSome» ex).label ≠ 0 then
      GebBoot.«Modules.declareAll»
        (GebBoot.«Modules.withInstance»
          (GebBoot.«Modules.mkSt» (GebBoot.«Modules.stVis» s) (GebBoot.«Modules.stOut» s2)
            (GebBoot.«Modules.stReg» s2) (GebBoot.«Modules.stEx» s)
            (GebBoot.«Modules.memberSub» inst :: GebBoot.«Modules.stMem» s)
            (GebBoot.«Modules.modNode» inst (GebBoot.«Modules.stMem» s2)
              (Const.children (GebBoot.«Prelude.get» ex)) :: GebBoot.«Modules.stMods» s2)
            (GebBoot.«Modules.stPx» s2))
          (GebBoot.«Modules.mkList» (GebBoot.«Modules.atomOf» inst :: GebBoot.«Modules.atomOf» p ::
            GebBoot.«Modules.certificates» (GebBoot.«Modules.stVis» s)
              (Const.children (Const.child d (leaf 0)))
              (Const.children (GebBoot.«Prelude.get» targs)))))
        (GebBoot.«Modules.importAs» as (Const.children (GebBoot.«Prelude.get» ex)))
    else GebBoot.«Modules.stFail»
  else GebBoot.«Modules.stFail»

/-- The import of a module with parameters written in Geb mirrors Lean's, where the module's
parameters are at most its shape's arity, given
elaborations of its forms that mirror each other and keep a property of Lean's states that
depends on the names declared with type parameters and their declarations alone, and
elaborations that keep whether the block is elaborated at opaque arguments. -/
theorem importTemplate_mirrors {grec : Tree → ModSt → Tree → ModSt} {lrec : ElabK}
    {Q : ElabState → Prop}
    (hQ : ∀ st st', st'.polys = st.polys → st'.decls = st.decls → Q st → Q st')
    {s : ModSt} {st : ElabState} (h : StRel RegRel ModsRel s st) (hq : Q st)
    (hctx : ∀ s' st', UseRel RegRel ModsRel st s' st' → EmitCtx RegRel ModsRel grec lrec s' st')
    (hgen : ∀ pre, KeepsGeneric (lrec pre)) (pre : Ident) (d : Tree) (params : List SExp)
    (shape : Shape) (exports : List Ident) (forms : List SExp) (scope : Visible)
    (hd : ModRel d (.template params shape exports forms scope)) (p : Ident) (args : List SExp)
    (hargs : ∀ a ∈ args, Plain a) (as? : Option Ident)
    (hlen : params.length ≤ shapeArity shape)
    (hrec : ∀ f ∈ forms, ∀ s' st', StRel RegRel ModsRel s' st' → Q st' →
      Mirrors (fun s a ↦ StRel RegRel ModsRel s a ∧ Q a)
        (grec (nameTree (pre ++ '/' :: as?.getD p)) s' (sexpTree f))
        (lrec (pre ++ '/' :: as?.getD p) st' f))
    (hfail : ∀ s' e, s'.1 = leaf 0 →
      (grec (nameTree (pre ++ '/' :: as?.getD p)) s' e).1 = leaf 0) :
    Mirrors (fun s a ↦ StRel RegRel ModsRel s a ∧ Q a)
      (gebImportTemplate grec (nameTree pre) s d (nameTree p) (args.map sexpTree)
        (encOpt (as?.map nameTree)))
      (importTemplate lrec pre st p args as? params shape exports forms scope) := by
  obtain ⟨-, hd0, hd1, hd2, hd3, hd4, hps, -⟩ := hd
  unfold gebImportTemplate importTemplate
  dsimp only
  rw [hd4, length_eq, length_eq, List.length_map, List.length_map]
  by_cases hl : shape.length = args.length
  · have hb : (shape.length == args.length) = true := beq_iff_eq.mpr hl
    have hb' : (shape.length != args.length) = false := by rw [bne, hb]; rfl
    simp only [eq_ofBool, hb, hb', label_ofBool, Bool.false_eq_true, ↓reduceIte,
      telescopeArgs_eq shape args hl hargs]
    have hpl : ∀ targs, telescopeArgs shape args = .ok targs → ∀ a ∈ targs, Plain a :=
      fun _ ht ↦ plain_telescopeArgs hargs ht
    have hlen : ∀ targs, telescopeArgs shape args = .ok targs → params.length ≤ targs.length :=
      fun _ ht ↦ (telescopeArgs_length hl ht).symm ▸ hlen
    revert hpl hlen
    cases telescopeArgs shape args with
    | error e =>
      intro _ _
      rfl
    | ok targs =>
      intro hpl hlen
      have htl := hlen targs rfl
      have htp := hpl targs rfl
      clear hlen hpl
      have hinst : GebBoot.«Modules.nameCat» (nameTree pre) (leaf 47)
          (if (GebBoot.«Prelude.isSome» (encOpt (as?.map nameTree))).label ≠ 0 then
            GebBoot.«Prelude.get» (encOpt (as?.map nameTree)) else nameTree p) =
          nameTree (pre ++ '/' :: as?.getD p) := by
        rw [show (47 : ℕ) = '/'.toNat from rfl, ← nameCat_eq]
        cases as? with
        | none => rfl
        | some a => rfl
      rw [hinst]
      simp only [one_ne_zero, ne_eq, not_false_eq_true, ↓reduceIte, resTree, isSome_encOpt,
        Option.isSome_some, FreeTopos.Agreement.Base.ofBool_true, label_leaf, get_encOpt,
        FreeTopos.Agreement.Base.node_leaf, ok_bind, InstancesMirror.children_mk]
      have hm := instantiate_mirrors hQ h hq hctx d params exports forms scope hd0 hd1 hd2 hd3
        hps (pre ++ '/' :: as?.getD p) targs htp htl hrec hfail
      have hc : ∀ st2, instantiate lrec st params exports forms scope (pre ++ '/' :: as?.getD p)
          targs = .ok st2 → _ := fun _ ht ↦ instantiate_cert_args ht
      have hg : ∀ st2, instantiate lrec st params exports forms scope (pre ++ '/' :: as?.getD p)
          targs = .ok st2 → _ := fun _ ht ↦ instantiate_generic hgen ht
      revert hm hc hg
      generalize GebBoot.«Modules.instantiate» grec s d (nameTree (pre ++ '/' :: as?.getD p))
        (targs.map sexpTree) = s2
      cases instantiate lrec st params exports forms scope (pre ++ '/' :: as?.getD p) targs with
      | error e =>
        intro hm _ _
        change s2.1 = leaf 0 at hm
        simp only [hm, label_leaf, not_true_eq_false, ↓reduceIte]
        rfl
      | ok st2 =>
        intro hm hc hg
        have hc := hc st2 rfl
        have hg := hg st2 rfl
        obtain ⟨hok, h2, hq2⟩ := hm
        simp only [hok, label_leaf, one_ne_zero, not_false_eq_true, ↓reduceIte, exportsOf_eq h2,
          ok_bind]
        unfold exportsTree
        cases exportsOf st2 with
        | error _ => rfl
        | ok ex =>
          simp only [isSome_encOpt, Option.isSome_some, FreeTopos.Agreement.Base.ofBool_true,
            label_leaf, one_ne_zero, not_false_eq_true, ↓reduceIte, get_encOpt, ok_bind,
            InstancesMirror.children_mk]
          rw [importAs_eq, hd0, certificates_eq h.vis params targs hps htp htl hc,
            atomOf_eq, atomOf_eq, outTree_atom, outTree_atom, ← List.map_cons, ← List.map_cons,
            mkList_sexpTree]
          have h3 : StRel RegRel ModsRel (GebBoot.«Modules.mkSt» (GebBoot.«Modules.stVis» s)
              (GebBoot.«Modules.stOut» s2) (GebBoot.«Modules.stReg» s2) (GebBoot.«Modules.stEx» s)
              (GebBoot.«Modules.memberSub» (nameTree (pre ++ '/' :: as?.getD p)) ::
                GebBoot.«Modules.stMem» s)
              (GebBoot.«Modules.modNode» (nameTree (pre ++ '/' :: as?.getD p))
                (GebBoot.«Modules.stMem» s2) (ex.map pairTree) :: GebBoot.«Modules.stMods» s2)
              (GebBoot.«Modules.stPx» s2))
              { st2 with
                vis := st.vis
                exports := st.exports
                members := st.members ++ [.sub (pre ++ '/' :: as?.getD p)]
                mods := st2.mods ++ [⟨pre ++ '/' :: as?.getD p, st2.members, ex⟩] } := by
            refine ⟨rfl, h.vis, h2.out, h2.reg, h.ex, ?_, ?_,
              pxRel_withState h2.px rfl rfl rfl rfl rfl rfl⟩
            · change _ :: GebBoot.«Modules.stMem» s = ((st.members ++ _).map memTree).reverse
              rw [h.mem, List.map_append, List.reverse_append]
              rfl
            · change _ :: GebBoot.«Modules.stMods» s2 = ((st2.mods ++ _).map modTree).reverse
              rw [h2.mods, List.map_append, List.reverse_append, h2.mem]
              change Const.node (leaf 0) (nameTree (pre ++ '/' :: as?.getD p) ::
                Const.node (leaf 0) (GebBoot.«Prelude.reverse» _) ::
                  GebBoot.«Prelude.single» (Const.node (leaf 0) _)) :: _ = _
              rw [reverse_eq, List.reverse_reverse, single_eq]
              rfl
          refine mirrors_and (declareAll_mirrors _ (withInstance_rel h3 _ st.generic hg))
            fun st' hst' ↦ ?_
          obtain ⟨hp, hd, -⟩ := declareAll_keeps _ hst'
          exact hQ st2 st' hp hd hq2
  · have hb : (shape.length == args.length) = false := beq_false_of_ne hl
    have hb' : (shape.length != args.length) = true := by rw [bne, hb]; rfl
    simp only [eq_ofBool, hb, hb', label_ofBool, Bool.false_eq_true, ↓reduceIte]
    rfl

/-! ## The elaboration of an import -/

/-- The arguments of an import whose forms are {name}`Plain` are {name}`Plain`. -/
theorem importSpec_plain {cs : List SExp} (hcs : ∀ c ∈ cs, Plain c) {p : Ident}
    {args : List SExp} {as? : Option Ident}
    (h : importSpec (slist cs) = some (p, args, as?)) : ∀ a ∈ args, Plain a := by
  have hm : ∀ m ∈ cs, ∀ q : Option (Ident × List SExp),
      (match m.label, m.children with
        | some p, _ => some (p, [])
        | none, h :: args => h.label.map fun p ↦ (p, args)
        | none, [] => none) = q → ∀ pa ∈ q, ∀ a ∈ pa.2, Plain a := by
    intro m hmc q hq pa hpa a ha
    obtain ⟨b, ms, rfl⟩ : ∃ b ms, m = RoseTree.node b ms :=
      ⟨_, _, (RoseTree.node_label_children m).symm⟩
    have hp := hcs _ hmc
    rw [plain_node] at hp
    subst hq
    rcases b with _ | b
    · rcases ms with _ | ⟨c, ms⟩
      · cases hpa
      · simp only [RoseTree.label_node, RoseTree.children_node] at hpa
        rcases hl : c.label with _ | l
        · rw [hl] at hpa
          cases hpa
        · rw [hl] at hpa
          cases hpa
          exact hp.2 a (List.mem_cons_of_mem _ ha)
    · cases hpa
      cases ha
  unfold importSpec at h
  rcases cs with _ | ⟨k, _ | ⟨m, _ | ⟨a, _ | ⟨n, _ | ⟨x, cs⟩⟩⟩⟩⟩
  · cases h
  · cases h
  · simp only [slist, RoseTree.children_node, Option.map_eq_some_iff] at h
    obtain ⟨⟨p', args'⟩, hs, he⟩ := h
    cases he
    exact hm m (List.mem_cons_of_mem _ List.mem_cons_self) _ hs _ rfl
  · cases h
  · simp only [slist, RoseTree.children_node] at h
    split at h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨⟨p', args'⟩, hs, nm, -, he⟩ := h
      cases he
      exact hm m (List.mem_cons_of_mem _ List.mem_cons_self) _ hs _ rfl
    · cases h
  · simp only [slist, RoseTree.children_node, reduceCtorEq] at h

/-- The elaboration of an import written in Geb mirrors Lean's, where each module with parameters
registered has at most its shape's arity of parameters, given elaborations of the forms of the
module it names that mirror each other and keep a property of Lean's states that depends on the
names declared with type parameters and their declarations alone, and elaborations that keep
whether the block is elaborated at opaque arguments. -/
theorem elabImport_mirrors {grec : Tree → ModSt → Tree → ModSt} {lrec : ElabK}
    {Q : ElabState → Prop}
    (hQ : ∀ st st', st'.polys = st.polys → st'.decls = st.decls → Q st → Q st')
    {s : ModSt} {st : ElabState} (h : StRel RegRel ModsRel s st) (hq : Q st)
    (hctx : ∀ s' st', UseRel RegRel ModsRel st s' st' → EmitCtx RegRel ModsRel grec lrec s' st')
    (hgen : ∀ pre, KeepsGeneric (lrec pre)) (pre : Ident) (kw : SExp) (rest : List SExp)
    (hkw : Plain kw) (hrest : ∀ c ∈ rest, Plain c)
    (hx : isKw kw "export" = false) (hi : isKw kw "import" = true)
    (hlen : ∀ p params shape exports forms scope,
      st.reg.lookup p = some (.template params shape exports forms scope) →
      params.length ≤ shapeArity shape)
    (hrec : ∀ x, ∀ p params shape exports forms scope,
      st.reg.lookup p = some (.template params shape exports forms scope) →
      ∀ f ∈ forms, ∀ s' st', StRel RegRel ModsRel s' st' → Q st' →
        Mirrors (fun s a ↦ StRel RegRel ModsRel s a ∧ Q a)
          (grec (nameTree x) s' (sexpTree f)) (lrec x st' f))
    (hfail : ∀ x s' e, s'.1 = leaf 0 → (grec (nameTree x) s' e).1 = leaf 0) :
    Mirrors (fun s a ↦ StRel RegRel ModsRel s a ∧ Q a)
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
    have hargs : ∀ a ∈ args, Plain a := importSpec_plain hcs hsp
    simp only [Option.map_some, isSome_encOpt, Option.isSome_some, get_encOpt, specTree,
      FreeTopos.Agreement.Base.ofBool_true, label_leaf, one_ne_zero, not_false_eq_true,
      ↓reduceIte, TrieMirror.child_eq, FreeTopos.Agreement.Base.node_leaf,
      RoseTree.children_node, List.getD_cons_zero, List.getD_cons_succ, Const.children]
    have hr := h.reg p
    simp only [need, pure_bind]
    have hlen' := hlen p
    have hrec' := hrec (pre ++ '/' :: as?.getD p) p
    revert hr hlen' hrec'
    cases st.reg.lookup p with
    | none =>
      intro hr _ _
      simp only [hr, isSome_encOpt, Option.isSome_none, FreeTopos.Agreement.Base.ofBool_false,
        label_leaf, not_true_eq_false, ↓reduceIte]
      rfl
    | some d =>
      cases d with
      | plain ex =>
        rintro ⟨u, hu, rfl⟩ _ _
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
          refine mirrors_and (declareAll_mirrors _ h) fun st' hst' ↦ ?_
          obtain ⟨hp, hd, -⟩ := declareAll_keeps _ hst'
          exact hQ st st' hp hd hq
      | iface entries =>
        rintro ⟨u, hu, rfl, _⟩ _ _
        simp only [hu, isSome_encOpt, get_encOpt, Option.isSome_some,
          FreeTopos.Agreement.Base.ofBool_true, label_leaf, one_ne_zero, not_false_eq_true,
          ↓reduceIte, Const.label, FreeTopos.Agreement.Base.node_leaf, RoseTree.label_node,
          eq_ofBool, Nat.reduceBEq, FreeTopos.Agreement.Base.ofBool_false, not_true_eq_false,
          beq_self_eq_true]
        rfl
      | template params shape exports forms scope =>
        rintro ⟨u, hu, hd⟩ hlen' hrec'
        have hm := importTemplate_mirrors hQ h hq hctx hgen pre u params shape exports forms scope
          hd p args hargs as? (hlen' params shape exports forms scope rfl)
          (hrec' params shape exports forms scope rfl) (hfail _)
        unfold gebImportTemplate at hm
        dsimp only at hm
        have hl1 : Const.label u = leaf 1 := hd.1
        simp only [hu, get_encOpt, isSome_encOpt, Option.isSome_some,
          FreeTopos.Agreement.Base.ofBool_true, label_leaf, one_ne_zero, not_false_eq_true,
          ↓reduceIte, hl1, eq_ofBool]
        simp only [TrieMirror.child_eq, isSome_encOpt] at hm
        exact hm

/-! ## The elaboration of a module with parameters -/

/-- The elaboration of a module some of whose forms are parameters once its named telescopes are
expanded: its instance at opaque arguments written, and the module registered as a template. -/
theorem elabStep_moduleTemplate (rec : ElabK) (pre : Ident) (st : ElabState) (kw : SExp)
    (n : Ident) (forms : List SExp) (hx : isKw kw "export" = false)
    (hi : isKw kw "import" = false) (hm : isKw kw "module" = true) {forms' : List SExp}
    {shape : Shape} (he : expandTelescopes st.reg forms = .ok (forms', shape))
    {params others exs body : List SExp} (hs : splitHead "parameter" forms' = (params, others))
    (hp : params.isEmpty = false) (hs' : splitHead "export" others = (exs, body)) :
    elabStep rec pre st (slist (kw :: atom n :: forms)) = (do
      let r ← genericOf rec st params
        (exs.flatMap fun x ↦ (x.children.drop 1).filterMap (·.label)) body st.vis (qualify pre n)
      pure { st with
        out := st.out ++ [r.1]
        reg := st.reg ++ [(qualify pre n, .template params shape
          (exs.flatMap fun x ↦ (x.children.drop 1).filterMap (·.label)) body st.vis)]
        users := r.2 }) := by
  unfold elabStep
  rw [show slist (kw :: atom n :: forms) = RoseTree.node none (kw :: atom n :: forms) from rfl]
  simp only [RoseTree.label_node, RoseTree.children_node, hx, hi, hm, Bool.false_eq_true,
    ↓reduceIte, he, label_atom, need, pure_bind, ok_bind, hs, hp, hs']

/-- The forms headed by a keyword written in Geb are those {name}`Geb.Kernel.headedBy` finds. -/
theorem withHead_eq (k : String) (forms : List SExp) (hf : ∀ f ∈ forms, Plain f) :
    GebBoot.«Modules.withHead» (nameTree k.toList) (forms.map sexpTree) =
      (forms.filter (headedBy k)).map sexpTree := by
  change Const.foldr _ _ _ = _
  rw [Const.foldr]
  refine List.rec (fun _ ↦ rfl) (fun x xs ih hf ↦ ?_) forms hf
  rw [List.map_cons, List.foldr_cons, ih fun y hy ↦ hf y (List.mem_cons_of_mem _ hy),
    headed_eq k x (hf x List.mem_cons_self), List.filter_cons]
  cases headedBy k x <;> rfl

/-- The forms not headed by a keyword written in Geb are those {name}`Geb.Kernel.headedBy`
rejects. -/
theorem withoutHead_eq (k : String) (forms : List SExp) (hf : ∀ f ∈ forms, Plain f) :
    GebBoot.«Modules.withoutHead» (nameTree k.toList) (forms.map sexpTree) =
      (forms.filter fun e ↦ !headedBy k e).map sexpTree := by
  change Const.foldr _ _ _ = _
  rw [Const.foldr]
  refine List.rec (fun _ ↦ rfl) (fun x xs ih hf ↦ ?_) forms hf
  rw [List.map_cons, List.foldr_cons, ih fun y hy ↦ hf y (List.mem_cons_of_mem _ hy),
    headed_eq k x (hf x List.mem_cons_self), List.filter_cons]
  cases headedBy k x <;> rfl

/-- A form headed by a keyword is a list. -/
theorem label_of_headedBy {k : String} {x : SExp} (hp : Plain x) (hh : headedBy k x = true) :
    x.label = none := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, x = RoseTree.node a cs :=
    ⟨_, _, (RoseTree.node_label_children x).symm⟩
  rw [plain_node] at hp
  cases a with
  | none => rfl
  | some t =>
    obtain rfl := hp.1 t rfl
    simp only [headedBy, RoseTree.children_node, List.head?_nil, Option.any_none,
      Bool.false_eq_true] at hh

/-- The names a module's export lists name, written in Geb, are those Lean reads. -/
theorem exportNames_eq (exs : List SExp) (hl : ∀ x ∈ exs, x.label = none) :
    GebBoot.«Modules.concat» (Const.foldr (fun x r ↦
        GebBoot.«Modules.atomNames» (List.drop 1 (RoseTree.children x)) :: r) []
        (exs.map sexpTree)) =
      (exs.flatMap fun x ↦ (x.children.drop 1).filterMap (·.label)).map nameTree := by
  rw [concat_eq, Const.foldr]
  refine List.rec (fun _ ↦ rfl) (fun x xs ih hl ↦ ?_) exs hl
  obtain ⟨cs, rfl⟩ : ∃ cs, x = slist cs :=
    ⟨x.children, (RoseTree.node_label_children x).symm.trans
      (by rw [hl x List.mem_cons_self]; rfl)⟩
  rw [List.map_cons, List.foldr_cons, List.flatten_cons,
    ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy), List.flatMap_cons, List.map_append,
    sexpTree_slist, RoseTree.children_node, ← List.map_drop, atomNames_eq,
    show (slist cs).children = cs from RoseTree.children_node _ _]

/-- The elaboration of a module some of whose forms are parameters once its named telescopes are
expanded written in Geb mirrors Lean's, given elaborations of the forms of its instance at opaque
arguments that mirror each other and keep a property of Lean's states that depends on the names
declared with type parameters and their declarations alone. -/
theorem elabModuleTemplate_mirrors {grec : Tree → ModSt → Tree → ModSt} {lrec : ElabK}
    {Q : ElabState → Prop}
    (hQ : ∀ st st', st'.polys = st.polys → st'.decls = st.decls → Q st → Q st')
    {s : ModSt} {st : ElabState} (h : StRel RegRel ModsRel s st) (hq : Q st)
    (hctx : ∀ s' st', UseRel RegRel ModsRel st s' st' → EmitCtx RegRel ModsRel grec lrec s' st')
    (pre : Ident) (kw : SExp) (n : Ident) (forms : List SExp) (hforms : ∀ f ∈ forms, Plain f)
    (hx : isKw kw "export" = false) (hi : isKw kw "import" = false)
    (hm : isKw kw "module" = true) {forms' : List SExp} {shape : Shape}
    (he : expandTelescopes st.reg forms = .ok (forms', shape))
    {params others exs body : List SExp} (hs : splitHead "parameter" forms' = (params, others))
    (hp : params.isEmpty = false) (hs' : splitHead "export" others = (exs, body))
    (hrec : ∀ f ∈ body, ∀ s' st', StRel RegRel ModsRel s' st' → Q st' →
      Mirrors (fun s a ↦ StRel RegRel ModsRel s a ∧ Q a)
        (grec (nameTree (qualify pre n ++ '%' :: ['g', 'e', 'n', 'e', 'r', 'i', 'c'])) s'
          (sexpTree f))
        (lrec (qualify pre n ++ '%' :: ['g', 'e', 'n', 'e', 'r', 'i', 'c']) st' f))
    (hfail : ∀ s' e, s'.1 = leaf 0 →
      (grec (nameTree (qualify pre n ++ '%' :: ['g', 'e', 'n', 'e', 'r', 'i', 'c'])) s' e).1 =
        leaf 0) :
    Mirrors (fun s a ↦ StRel RegRel ModsRel s a ∧ Q a)
      (GebBoot.«Modules.elabStep» grec (nameTree pre) s (sexpTree (slist (kw :: atom n :: forms))))
      (elabStep lrec pre st (slist (kw :: atom n :: forms))) := by
  have hforms' := plain_expandTelescopes (ifacesPlain_of_regRel h.reg) forms hforms he
  rw [elabStep_moduleTemplate lrec pre st kw n forms hx hi hm he hs hp hs']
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
    expandTelescopesG_eq _ _ (ifaceRel_of_regRel h.reg) forms hforms, he]
  simp only [resX_ok, isSome_encOpt, get_encOpt, Option.isSome_some, xfTree, child_node2_zero,
    child_node2_one, Const.children, FreeTopos.Agreement.Base.node_leaf, RoseTree.children_node,
    FreeTopos.Agreement.Base.ofBool_true, label_leaf, one_ne_zero, not_false_eq_true,
    ↓reduceIte, not_true_eq_false, List.length_map, show 1 < forms.length + 1 + 1 by omega,
    decide_true, kwParameter_eq, withHead_eq "parameter" forms' hforms',
    withoutHead_eq "parameter" forms' hforms']
  have hpar : forms'.filter (headedBy "parameter") = params := congrArg Prod.fst hs
  have hoth : forms'.filter (fun e ↦ !headedBy "parameter" e) = others := congrArg Prod.snd hs
  have hexs : others.filter (headedBy "export") = exs := congrArg Prod.fst hs'
  have hbod : others.filter (fun e ↦ !headedBy "export" e) = body := congrArg Prod.snd hs'
  have hpo : ∀ f ∈ others, Plain f := fun f hf ↦
    hforms' f (List.mem_of_mem_filter (hoth ▸ hf))
  have hps : ∀ x ∈ params, Plain x ∧ x.label = none := fun x hx' ↦ by
    rw [← hpar] at hx'
    have hm' := List.mem_filter.mp hx'
    exact ⟨hforms' x hm'.1, label_of_headedBy (hforms' x hm'.1) hm'.2⟩
  have hbp : ∀ x ∈ body, Plain x := fun x hx' ↦ hpo x (List.mem_of_mem_filter (hbod ▸ hx'))
  have hel : ∀ x ∈ exs, x.label = none := fun x hx' ↦ by
    rw [← hexs] at hx'
    have hm' := List.mem_filter.mp hx'
    exact label_of_headedBy (hpo x hm'.1) hm'.2
  rw [hpar, hoth, withHead_eq "export" others hpo, withoutHead_eq "export" others hpo, hexs,
    hbod, exportNames_eq exs hel, List.isEmpty_map, hp]
  simp only [Bool.not_false, FreeTopos.Agreement.Base.ofBool_true, label_leaf, one_ne_zero,
    not_false_eq_true, ↓reduceIte]
  set exports : List Ident := exs.flatMap fun x ↦ (x.children.drop 1).filterMap (·.label)
    with hexp
  set d : Tree := RoseTree.node 1 (RoseTree.node 0 (params.map sexpTree) ::
    RoseTree.node 0 (exports.map nameTree) :: RoseTree.node 0 (body.map sexpTree) ::
      GebBoot.«Modules.stVis» s :: GebBoot.«Prelude.single» (RoseTree.node 0 (shape.map shTree)))
    with hd
  have hd0 : Const.children (Const.child d (leaf 0)) = params.map sexpTree := by
    simp only [hd, TrieMirror.child_eq, RoseTree.children_node, label_leaf, List.getD_cons_zero,
      Const.children]
  have hd1 : Const.children (Const.child d (leaf 1)) = exports.map nameTree := by
    simp only [hd, TrieMirror.child_eq, RoseTree.children_node, label_leaf, List.getD_cons_zero,
      List.getD_cons_succ, Const.children]
  have hd2 : Const.children (Const.child d (leaf 2)) = body.map sexpTree := by
    simp only [hd, TrieMirror.child_eq, RoseTree.children_node, label_leaf, List.getD_cons_zero,
      List.getD_cons_succ, Const.children]
  have hd3 : VisRel (Const.child d (leaf 3)) st.vis := by
    simp only [hd, TrieMirror.child_eq, RoseTree.children_node, label_leaf, List.getD_cons_zero,
      List.getD_cons_succ]
    exact h.vis
  have hmod : params.length ≤ shapeArity shape →
      ModRel d (.template params shape exports body st.vis) := fun hb ↦ by
    refine ⟨?_, hd0, hd1, hd2, hd3, ?_, hps, hbp, hb⟩
    · simp only [hd, Const.label, RoseTree.label_node]
    · simp only [hd, TrieMirror.child_eq, RoseTree.children_node, label_leaf, List.getD_cons_zero,
        List.getD_cons_succ, single_eq, Const.children]
  rw [genericOf_eq_encOpt hQ h hq hctx d params exports body st.vis hd0 hd1 hd2 hd3 hps
    (qualify pre n) hrec hfail]
  cases hg : genericOf lrec st params exports body st.vis (qualify pre n) with
  | error e =>
    simp only [Except.toOption, Option.map_none, isSome_encOpt, Option.isSome_none,
      FreeTopos.Agreement.Base.ofBool_false, label_leaf, not_true_eq_false, ↓reduceIte]
    rfl
  | ok r =>
    simp only [Except.toOption, Option.map_some, isSome_encOpt, Option.isSome_some,
      FreeTopos.Agreement.Base.ofBool_true, label_leaf, one_ne_zero, not_false_eq_true,
      ↓reduceIte, get_encOpt, ok_bind]
    have hb := genericOf_within (lrec := lrec) (st := st) (exports := exports) (body := body)
      (scope := st.vis) (path := qualify pre n) he (by rw [hs]; exact hg)
    rw [hs] at hb
    refine ⟨rfl, ⟨rfl, h.vis, ?_, trieRel_putNew h.reg _ (hmod hb), h.ex, h.mem, h.mods,
      pxRel_withState h.px rfl rfl rfl rfl rfl rfl⟩, hQ st _ rfl rfl hq⟩
    change _ :: GebBoot.«Modules.stOut» s = ((st.out ++ [r.1]).map sexpTree).reverse
    rw [h.out, List.map_append, List.reverse_append]
    rfl

/-- Forms none of which a filter keeps are each rejected by it. -/
theorem forall_of_filter_nil {α : Type} {p : α → Bool} :
    ∀ l : List α, l.filter p = [] → ∀ x ∈ l, p x = false := by
  intro l
  refine List.rec (fun _ x hx ↦ absurd hx List.not_mem_nil) (fun a l ih h x hx ↦ ?_) l
  rw [List.filter_cons] at h
  cases hpa : p a with
  | true =>
    rw [hpa] at h
    exact nomatch h
  | false =>
    rw [hpa] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hpa
    · exact ih h x hx

/-- The elaboration of a module written in Geb mirrors Lean's, given elaborations of forms that
mirror each other and keep a property of Lean's states that depends on the names declared with
type parameters and their declarations alone. -/
theorem elabModule_mirrors {grec : Tree → ModSt → Tree → ModSt} {lrec : ElabK}
    {Q : ElabState → Prop}
    (hQ : ∀ st st', st'.polys = st.polys → st'.decls = st.decls → Q st → Q st')
    {s : ModSt} {st : ElabState} (h : StRel RegRel ModsRel s st) (hq : Q st)
    (hctx : ∀ s' st', UseRel RegRel ModsRel st s' st' → EmitCtx RegRel ModsRel grec lrec s' st')
    (pre : Ident) (kw : SExp) (rest : List SExp) (hrest : ∀ c ∈ rest, Plain c)
    (hx : isKw kw "export" = false) (hi : isKw kw "import" = false)
    (hm : isKw kw "module" = true)
    (hrec : ∀ x f, Plain f → ∀ s' st', StRel RegRel ModsRel s' st' → Q st' →
      Mirrors (fun s a ↦ StRel RegRel ModsRel s a ∧ Q a) (grec (nameTree x) s' (sexpTree f))
        (lrec x st' f))
    (hfail : ∀ x s' e, s'.1 = leaf 0 → (grec (nameTree x) s' e).1 = leaf 0) :
    Mirrors (fun s a ↦ StRel RegRel ModsRel s a ∧ Q a)
      (GebBoot.«Modules.elabStep» grec (nameTree pre) s (sexpTree (slist (kw :: rest))))
      (elabStep lrec pre st (slist (kw :: rest))) := by
  rcases rest with _ | ⟨m, forms⟩
  · have hl : elabStep lrec pre st (slist [kw]) = throw "a module is not named" := by
      unfold elabStep
      rw [show slist [kw] = RoseTree.node none [kw] from rfl]
      simp only [RoseTree.label_node, RoseTree.children_node, hx, hi, hm, Bool.false_eq_true,
        ↓reduceIte]
    rw [hl]
    unfold GebBoot.«Modules.elabStep»
    simp only [h.ok, label_sexpTree_slist, children_slist, isList_sexpTree, label_slist, at_eq,
      eq_ofBool, nonEmpty_eq, label_leaf, List.map_cons, List.map_nil, List.isEmpty_cons,
      List.getD_cons_zero, kwExport_eq, kwImport_eq, kwModule_eq, named_eq, hx, hi,
      hm, Option.isNone_none, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte,
      Nat.reduceBEq, Bool.not_false, FreeTopos.Agreement.Base.ofBool_false,
      FreeTopos.Agreement.Base.ofBool_true, not_true_eq_false, length_eq, List.length_cons,
      List.length_nil, FreeTopos.Agreement.Base.lt_leaf, zero_add, lt_self_iff_false,
      decide_false]
    rfl
  · have hforms : ∀ f ∈ forms, Plain f := fun f hf ↦ hrest f (List.mem_cons_of_mem _ hf)
    have hmp : Plain m := hrest m List.mem_cons_self
    cases hml : m.label with
    | none =>
      have hl : elabStep lrec pre st (slist (kw :: m :: forms)) =
          .error "a module is not named" := by
        unfold elabStep
        rw [show slist (kw :: m :: forms) = RoseTree.node none (kw :: m :: forms) from rfl]
        simp only [RoseTree.label_node, RoseTree.children_node, hx, hi, hm, Bool.false_eq_true,
          ↓reduceIte, hml, need]
        rfl
      rw [hl]
      unfold GebBoot.«Modules.elabStep»
      simp only [h.ok, label_sexpTree_slist, children_slist, isList_sexpTree, label_slist, at_eq,
        eq_ofBool, nonEmpty_eq, label_leaf, List.map_cons, List.isEmpty_cons,
        List.getD_cons_zero, kwExport_eq, kwImport_eq, kwModule_eq, named_eq, hx, hi,
        hm, Option.isNone_none, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte,
        Nat.reduceBEq, Bool.not_false, FreeTopos.Agreement.Base.ofBool_false,
        FreeTopos.Agreement.Base.ofBool_true, not_true_eq_false, List.getD_cons_succ,
        isAtom_sexpTree, hml, Option.isSome_none, ite_self]
      rfl
    | some n =>
      obtain rfl : m = atom n := by
        obtain ⟨a, cs, rfl⟩ : ∃ a cs, m = RoseTree.node a cs :=
          ⟨_, _, (RoseTree.node_label_children m).symm⟩
        rw [RoseTree.label_node] at hml
        subst hml
        rw [plain_node] at hmp
        obtain rfl := hmp.1 n rfl
        rfl
      have hforms' := fun r (he : expandTelescopes st.reg forms = .ok r) ↦
        plain_expandTelescopes (ifacesPlain_of_regRel h.reg) forms hforms he
      cases he : expandTelescopes st.reg forms with
      | error e =>
        have hl : elabStep lrec pre st (slist (kw :: atom n :: forms)) = .error e := by
          unfold elabStep
          rw [show slist (kw :: atom n :: forms) = RoseTree.node none (kw :: atom n :: forms)
            from rfl]
          simp only [RoseTree.label_node, RoseTree.children_node, hx, hi, hm,
            Bool.false_eq_true, ↓reduceIte, label_atom, need, pure_bind, he]
          rfl
        rw [hl]
        unfold GebBoot.«Modules.elabStep»
        simp only [h.ok, label_sexpTree_slist, children_slist, isList_sexpTree, label_slist,
          at_eq, eq_ofBool, nonEmpty_eq, label_leaf, List.map_cons, List.isEmpty_cons,
          List.getD_cons_zero, kwExport_eq, kwImport_eq, kwModule_eq, named_eq, hx, hi,
          hm, Option.isNone_none, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte,
          Nat.reduceBEq, Bool.not_false, FreeTopos.Agreement.Base.ofBool_false,
          FreeTopos.Agreement.Base.ofBool_true, not_true_eq_false, List.getD_cons_succ,
          isAtom_sexpTree, label_atom, Option.isSome_some, drop_eq, List.drop_succ_cons,
          List.drop_zero, length_eq, List.length_cons, FreeTopos.Agreement.Base.lt_leaf,
          expandTelescopesG_eq _ _ (ifaceRel_of_regRel h.reg) forms hforms, he, resX,
          isSome_encOpt, Option.isSome_none]
        rfl
      | ok r =>
        obtain ⟨forms', shape⟩ := r
        have hfp := hforms' _ he
        rcases hsp : splitHead "parameter" forms' with ⟨params, others⟩
        have hpar : forms'.filter (headedBy "parameter") = params := congrArg Prod.fst hsp
        have hoth : forms'.filter (fun e ↦ !headedBy "parameter" e) = others :=
          congrArg Prod.snd hsp
        cases hpe : params.isEmpty with
        | false =>
          rcases hs' : splitHead "export" others with ⟨exs, body⟩
          have hbod : others.filter (fun e ↦ !headedBy "export" e) = body :=
            congrArg Prod.snd hs'
          exact elabModuleTemplate_mirrors hQ h hq hctx pre kw n forms hforms hx hi hm he hsp hpe
            hs' (fun f hf ↦ hrec _ f (hfp f (List.mem_of_mem_filter
              (hoth ▸ List.mem_of_mem_filter (hbod ▸ hf))))) (hfail _)
        | true =>
          have hnp : ∀ f ∈ forms', headedBy "parameter" f = false :=
            forall_of_filter_nil forms' (hpar.trans (List.isEmpty_iff.mp hpe))
          exact elabModulePlain_mirrors (fun a b hp hd _ hq ↦ hQ a b hp hd hq) h hq grec lrec pre
            kw n forms hforms hx hi hm he hnp (fun f hf ↦ hrec _ f (hfp f hf)) (hfail _)

end GebTests.Prototypes.Kernel.TemplateMirror

end
