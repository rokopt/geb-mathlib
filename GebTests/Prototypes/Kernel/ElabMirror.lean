/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebTests.Prototypes.Kernel.PolyMirror

set_option doc.verso true

/-!
# The elaboration of forms written in Geb

The elaboration of one form in the elaboration of modules written in Geb,
{lit}`bootstrap/modules.geb`, in the Lean the bootstrap compiler emits ({lit}`GebBoot`), agrees
with {name}`Geb.Kernel.elabStep` in {lit}`Geb/Prototypes/Kernel/Modules.lean`, given
elaborations one level of nesting further in that mirror each other, and so at every depth of
nesting, {name}`Geb.Kernel.elabAt`, by induction on the depth.

A use of a declaration with type parameters, its name over arguments, is elaborated by both as
the declaration's instance, so the induction carries the mirroring of such uses with that of
forms. It also carries that the declarations with type parameters are in the domain
{lit}`Plain` and have type parameters ({lit}`DeclsOk`): Lean fails on a use without arguments,
which Geb reads as a use at no arguments, and no declaration has none.

## Main definitions

* {lit}`UsesMirror` — the elaborations of uses at a depth mirror each other.
* {lit}`ElabMirrors` — the elaborations of forms at a depth mirror each other.

## Main statements

* {lit}`elabStep_mirrors` — the elaboration of a form mirrors Lean's, given the elaborations one
  level of nesting further.
* {lit}`elabAt_generic` — no elaboration changes whether the block is elaborated at opaque
  arguments.
* {lit}`elabAt_mirrors` — at every depth, the elaborations of forms and of uses mirror Lean's.

## Tags

modules, elaboration, agreement, mirror
-/

@[expose] public section

namespace GebTests.Prototypes.Kernel.ElabMirror

open Geb Geb.Kernel Document GebTests.Prototypes.Kernel.ModulesMirror
  GebTests.Prototypes.Kernel.SerializeMirror GebTests.Prototypes.Kernel.TrieMirror
  GebTests.Prototypes.Kernel.InstancesMirror GebTests.Prototypes.Kernel.StateMirror
  GebTests.Prototypes.Kernel.DeclMirror GebTests.Prototypes.Kernel.ImportMirror
  GebTests.Prototypes.Kernel.StepMirror GebTests.Prototypes.Kernel.ParamMirror
  GebTests.Prototypes.Kernel.TemplateMirror GebTests.Prototypes.Kernel.PolyMirror
open Geb.Kernel.ModulesTests (sexpTree)
open scoped FinEnum

/-! ## Forms that are not lists headed by a form -/

/-- A form that is a name fails. -/
theorem elabStep_atom (rec : ElabK) (pre : Ident) (st : ElabState) (n : Ident) :
    ∃ e, elabStep rec pre st (atom n) = .error e := by
  unfold elabStep atom
  simp only [RoseTree.label_node, RoseTree.children_node]
  exact ⟨otherForm, rfl⟩

/-- A form that is the empty list fails. -/
theorem elabStep_nil (rec : ElabK) (pre : Ident) (st : ElabState) :
    ∃ e, elabStep rec pre st (slist []) = .error e := by
  unfold elabStep slist
  simp only [RoseTree.label_node, RoseTree.children_node]
  exact ⟨otherForm, rfl⟩

/-- A form that is a name fails, written in Geb. -/
theorem gebElabStep_atom (grec : Tree → ModSt → Tree → ModSt) (pre : Ident) (s : ModSt)
    (n : Ident) :
    GebBoot.«Modules.elabStep» grec (nameTree pre) s (sexpTree (atom n)) =
      GebBoot.«Modules.stFail» := by
  have h3 : (if s.1.label ≠ 0 then Const.eq (Const.label (sexpTree (atom n))) (leaf 3)
      else leaf 0).label = 0 := by
    rw [sexpTree_atom]
    split <;> rfl
  have hl : (if s.1.label ≠ 0 then
      if (GebBoot.«Reader.isList» (sexpTree (atom n))).label ≠ 0 then
        GebBoot.«Reader.nonEmpty» (Const.children (sexpTree (atom n)))
      else leaf 0
    else leaf 0).label = 0 := by
    rw [isList_sexpTree, label_atom]
    split <;> rfl
  unfold GebBoot.«Modules.elabStep»
  simp only [h3, hl]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]

/-- A form that is the empty list fails, written in Geb. -/
theorem gebElabStep_nil (grec : Tree → ModSt → Tree → ModSt) (pre : Ident) (s : ModSt) :
    GebBoot.«Modules.elabStep» grec (nameTree pre) s (sexpTree (slist [])) =
      GebBoot.«Modules.stFail» := by
  unfold GebBoot.«Modules.elabStep»
  simp only [label_sexpTree_slist, children_slist, isList_sexpTree, nonEmpty_eq, List.map_nil,
    List.isEmpty_nil, eq_ofBool, Nat.reduceBEq, Bool.not_true,
    FreeTopos.Agreement.Base.ofBool_false, ite_self, label_leaf, ne_eq, not_true_eq_false,
    ↓reduceIte]

/-! ## Declarations -/

/-- The elaboration of a declaration, a list headed by none of the module system's keywords. -/
theorem elabStep_decl (rec : ElabK) (pre : Ident) (st : ElabState) (kw : SExp)
    (rest : List SExp) (hx : isKw kw "export" = false) (hi : isKw kw "import" = false)
    (hm : isKw kw "module" = false) (hI : isKw kw "interface" = false) :
    elabStep rec pre st (slist (kw :: rest)) = elabDecl rec pre st (slist (kw :: rest)) := by
  conv_lhs => unfold elabStep slist
  simp only [RoseTree.label_node, RoseTree.children_node, hx, hi, hm, hI, Bool.false_eq_true,
    ↓reduceIte]
  rfl

/-- The elaboration of a declaration written in Geb. -/
theorem gebElabStep_decl (grec : Tree → ModSt → Tree → ModSt) (pre : Ident) (s : ModSt)
    (hs : s.1 = leaf 1) (kw : SExp) (rest : List SExp) (hx : isKw kw "export" = false)
    (hi : isKw kw "import" = false) (hm : isKw kw "module" = false)
    (hI : isKw kw "interface" = false) :
    GebBoot.«Modules.elabStep» grec (nameTree pre) s (sexpTree (slist (kw :: rest))) =
      GebBoot.«Modules.elabDecl» grec (nameTree pre) s (sexpTree (slist (kw :: rest))) := by
  conv_lhs => unfold GebBoot.«Modules.elabStep»
  simp only [hs, label_sexpTree_slist, children_slist, isList_sexpTree, label_slist, at_eq,
    eq_ofBool, nonEmpty_eq, label_leaf, List.map_cons, List.isEmpty_cons,
    List.getD_cons_zero, kwExport_eq, kwImport_eq, kwModule_eq, kwInterface_eq, named_eq, hx, hi,
    hm, hI, Option.isNone_none, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte,
    Nat.reduceBEq, Bool.not_false, FreeTopos.Agreement.Base.ofBool_false,
    FreeTopos.Agreement.Base.ofBool_true, not_true_eq_false]

/-! ## Forms -/

/-- The forms of the registry's modules with parameters are in the domain {name}`Plain`, and
their parameters at most as many as the arguments supplying their shapes. -/
theorem template_of_regRel {reg : Tree} {R : List (Ident × ModDef)} (h : RegRel reg R)
    (p : Ident) {params : List SExp} {shape : Shape} {exports : List Ident} {forms : List SExp}
    {scope : Visible} (hl : R.lookup p = some (.template params shape exports forms scope)) :
    (∀ f ∈ forms, Plain f) ∧ params.length ≤ shapeArity shape := by
  have hi := h p
  rw [hl] at hi
  obtain ⟨_, _, _, _, _, _, _, _, _, hf, hb⟩ := hi
  exact ⟨hf, hb⟩

/-- The elaboration of an export or an interface keeps the names declared with type parameters
and the declarations. -/
theorem elabStep_keeps (rec : ElabK) (pre : Ident) (st : ElabState) (kw : SExp)
    (rest : List SExp) (h : isKw kw "export" = true ∨ (isKw kw "export" = false ∧
      isKw kw "import" = false ∧ isKw kw "module" = false ∧ isKw kw "interface" = true))
    {a : ElabState} (ha : elabStep rec pre st (slist (kw :: rest)) = .ok a) :
    a.polys = st.polys ∧ a.decls = st.decls := by
  rcases h with hx | ⟨hx, hi, hm, hI⟩
  · rw [elabStep_export rec pre st kw rest hx] at ha
    cases ha
    exact ⟨rfl, rfl⟩
  · rw [elabStep_interface rec pre st kw rest hx hi hm hI] at ha
    rcases rest with _ | ⟨i, entries⟩
    · exact nomatch ha
    · obtain ⟨_, -, ha⟩ := bind_ok ha
      dsimp only at ha
      split at ha
      · obtain ⟨⟨_, _⟩, -, ha⟩ := bind_ok ha
        cases ha
        exact ⟨rfl, rfl⟩
      · exact nomatch ha

/-- The elaboration of a form written in Geb mirrors {name}`Geb.Kernel.elabStep` and keeps
{name}`DeclsOk`, given elaborations one level of nesting further in that mirror each other and
keep it, and the elaborations of the uses of a declaration with type parameters at opaque
arguments. -/
theorem elabStep_mirrors {grec : Tree → ModSt → Tree → ModSt} {lrec : ElabK}
    {s : ModSt} {st : ElabState} (h : StRel RegRel ModsRel s st) (hq : DeclsOk st)
    (hctx : ∀ s' st', UseRel RegRel ModsRel st s' st' → EmitCtx RegRel ModsRel grec lrec s' st')
    (hgen : ∀ pre, KeepsGeneric (lrec pre))
    (hrec : ∀ x f, Plain f → ∀ s' st', StRel RegRel ModsRel s' st' → DeclsOk st' →
      Mirrors (fun s a ↦ StRel RegRel ModsRel s a ∧ DeclsOk a)
        (grec (nameTree x) s' (sexpTree f)) (lrec x st' f))
    (hfail : ∀ x s' e, s'.1 = leaf 0 → (grec (nameTree x) s' e).1 = leaf 0)
    (pre : Ident) (e : SExp) (he : Plain e)
    (huse : ∀ kw rest (n : Ident) (names : List Ident) ctors scope, Plain kw →
      (∀ c ∈ rest, Plain c) → names ≠ [] → ctorClash st.decls pre (qualify pre n) ctors = false →
      UsesAt RegRel ModsRel grec lrec
        ((qualify pre n, ⟨names.length, qualify pre n⟩) ::
          ctorRefs pre ⟨names.length, qualify pre n⟩ ctors ++ st.polys)
        ((qualify pre n, ⟨names, kw, rest, scope, pre⟩) :: st.decls) (qualify pre n)
        names.length) :
    Mirrors (fun s a ↦ StRel RegRel ModsRel s a ∧ DeclsOk a)
      (GebBoot.«Modules.elabStep» grec (nameTree pre) s (sexpTree e))
      (elabStep lrec pre st e) := by
  have hQ : ∀ st st' : ElabState, st'.polys = st.polys → st'.decls = st.decls → DeclsOk st →
      DeclsOk st' := fun _ _ hp hd h ↦ declsOk_congr hp hd h
  have hfl : ∀ {r : Elab ElabState} {t : ModSt}, t = GebBoot.«Modules.stFail» →
      (∃ m, r = .error m) → Mirrors (fun s a ↦ StRel RegRel ModsRel s a ∧ DeclsOk a) t r := by
    rintro r t rfl ⟨m, rfl⟩
    rfl
  cases hl : e.label with
  | some n =>
    rw [eq_atom_of_plain he hl]
    exact hfl (gebElabStep_atom grec pre s n) (elabStep_atom lrec pre st n)
  | none =>
    have hcs := ((plain_node none e.children).mp
      (by rw [← hl, RoseTree.node_label_children]; exact he)).2
    rw [← RoseTree.node_label_children e, hl]
    rcases hch : e.children with _ | ⟨kw, rest⟩
    · exact hfl (gebElabStep_nil grec pre s) (elabStep_nil lrec pre st)
    · rw [hch] at hcs
      change Mirrors _ (GebBoot.«Modules.elabStep» grec (nameTree pre) s
        (sexpTree (slist (kw :: rest)))) (elabStep lrec pre st (slist (kw :: rest)))
      have hkw := hcs kw List.mem_cons_self
      have hrest : ∀ c ∈ rest, Plain c := fun c hc ↦ hcs c (List.mem_cons_of_mem _ hc)
      have hkeep : (isKw kw "export" = true ∨ (isKw kw "export" = false ∧
          isKw kw "import" = false ∧ isKw kw "module" = false ∧ isKw kw "interface" = true)) →
          ∀ a, elabStep lrec pre st (slist (kw :: rest)) = .ok a → DeclsOk a := fun hk a ha ↦
        let ⟨hp, hd⟩ := elabStep_keeps lrec pre st kw rest hk ha
        declsOk_congr hp hd hq
      cases hx : isKw kw "export"
      · cases hi : isKw kw "import"
        · cases hm : isKw kw "module"
          · cases hI : isKw kw "interface"
            · rw [gebElabStep_decl grec pre s h.ok kw rest hx hi hm hI,
                elabStep_decl lrec pre st kw rest hx hi hm hI]
              exact elabDecl_mirrors (hctx s st ⟨h, rfl, rfl⟩) pre kw hkw rest hrest hq
                fun n names hn ctors scope ↦ huse kw rest.tail n names ctors scope hkw
                  (fun c hc ↦ hrest c (List.mem_of_mem_tail hc)) hn
            · exact mirrors_and (elabInterface_mirrors h grec lrec pre kw rest hrest hx hi hm hI)
                (hkeep (Or.inr ⟨hx, hi, hm, hI⟩))
          · exact elabModule_mirrors hQ h hq hctx pre kw rest hrest hx hi hm hrec hfail
        · exact elabImport_mirrors hQ h hq hctx hgen pre kw rest hkw hrest hx hi
            (fun p _ _ _ _ _ hl ↦ (template_of_regRel h.reg p hl).2)
            (fun x p _ _ _ _ _ hl f hf ↦ hrec x f ((template_of_regRel h.reg p hl).1 f hf)) hfail
      · exact mirrors_and (elabExport_mirrors h grec lrec pre kw rest hx) (hkeep (Or.inl hx))

/-! ## Depths of nesting -/

theorem gebElabAt_zero :
    GebBoot.«Modules.elabAt» (leaf 0) = fun _ _ _ ↦ GebBoot.«Modules.stFail» := rfl

theorem gebElabAt_succ (n : ℕ) :
    GebBoot.«Modules.elabAt» (leaf (n + 1)) =
      fun pre s e ↦ GebBoot.«Modules.elabStep» (GebBoot.«Modules.elabAt» (leaf n)) pre s e :=
  rfl

/-- The elaboration of a form written in Geb keeps a state failed. -/
theorem gebElabAt_fail (n : ℕ) (x : Tree) (s : ModSt) (e : Tree) (hs : s.1 = leaf 0) :
    (GebBoot.«Modules.elabAt» (leaf n) x s e).1 = leaf 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [gebElabAt_succ]
    unfold GebBoot.«Modules.elabStep»
    simp only [hs, label_leaf, ne_eq, not_true_eq_false, ↓reduceIte]
    rfl

/-- A form elaborated written in Geb fails beyond the depth of nesting. -/
theorem elabAt_zero (pre : Ident) (st : ElabState) (e : SExp) :
    ∃ m, elabAt 0 pre st e = .error m :=
  ⟨_, rfl⟩

theorem elabAt_succ (n : ℕ) : elabAt (n + 1) = elabStep (elabAt n) :=
  rfl

/-! ## Uses -/

/-- The elaboration of a use, a list headed by a name, is its instance. -/
theorem elabStep_use (rec : ElabK) (pre : Ident) (st : ElabState) (p : Ident) (a : SExp)
    (args : List SExp) :
    elabStep rec pre st (RoseTree.node (some p) (a :: args)) = instanceOf rec st p (a :: args) := by
  unfold elabStep
  simp only [RoseTree.label_node, RoseTree.children_node]

/-- The elaboration of a use written in Geb is its instance. -/
theorem gebElabStep_use (grec : Tree → ModSt → Tree → ModSt) (x : Tree) (s : ModSt)
    (hs : s.1 = leaf 1) (u : SExp) :
    GebBoot.«Modules.elabStep» grec x s (useTree u) = GebBoot.«Modules.instanceOf» grec s
      (useTree u) := by
  unfold GebBoot.«Modules.elabStep» useTree
  simp only [hs, label_leaf, Const.label, RoseTree.label_node]
  rfl

/-- The elaborations of the uses of a declaration with type parameters at arguments without
uses, as many as its type parameters, mirror each other, from states related to one satisfying
{name}`DeclsOk`. -/
def UsesMirror (grec : Tree → ModSt → Tree → ModSt) (lrec : ElabK) : Prop :=
  ∀ st₀ s st p args, DeclsOk st₀ → UseRel RegRel ModsRel st₀ s st → (∀ a ∈ args, Bare a) →
    (∀ d, st₀.decls.lookup p = some d → d.params.length = args.length) →
    Mirrors (UseRel RegRel ModsRel st₀)
      (grec (Const.node (leaf 0) []) s (useTree (RoseTree.node (some p) args)))
      (lrec [] st (RoseTree.node (some p) args))

theorem emitCtx_of_usesMirror {grec : Tree → ModSt → Tree → ModSt} {lrec : ElabK}
    (hu : UsesMirror grec lrec) {s : ModSt} {st : ElabState} (h : StRel RegRel ModsRel s st)
    (hq : DeclsOk st) : EmitCtx RegRel ModsRel grec lrec s st :=
  ⟨h, fun s' st' p args hr hb hl ↦ hu st s' st' p args hq hr hb hl, h.px.bare, hq.2.2⟩

theorem usesMirror_zero : UsesMirror (GebBoot.«Modules.elabAt» (leaf 0)) (elabAt 0) :=
  fun _ _ _ _ _ _ _ _ _ ↦ rfl

/-- The elaborations of uses mirror each other one level of nesting further out. -/
theorem usesMirror_succ {n : ℕ} (hu : UsesMirror (GebBoot.«Modules.elabAt» (leaf n)) (elabAt n)) :
    UsesMirror (GebBoot.«Modules.elabAt» (leaf (n + 1))) (elabAt (n + 1)) := by
  intro st₀ s st p args hq hr hb hl
  obtain ⟨h, hp, hd⟩ := hr
  have hq' : DeclsOk st := declsOk_congr hp hd hq
  have hl' : ∀ d, st.decls.lookup p = some d → d.params.length = args.length := by
    rw [hd]
    exact hl
  have hm := instanceOf_mirrors (emitCtx_of_usesMirror hu h hq') hq'.1 p args hb hl'
  rw [gebElabAt_succ, elabAt_succ]
  dsimp only
  rw [gebElabStep_use _ _ _ h.ok]
  rcases args with _ | ⟨a, args⟩
  · have hn : st.decls.lookup p = none := by
      cases hx : st.decls.lookup p with
      | none => rfl
      | some d => exact absurd (List.length_eq_zero_iff.mp (hl' d hx)) (hq'.2.1 p d hx)
    obtain ⟨m, hm'⟩ := elabStep_atom (elabAt n) [] st p
    rw [show RoseTree.node (some p) [] = atom p from rfl, hm']
    cases hi : instanceOf (elabAt n) st p [] with
    | error _ =>
      rw [hi] at hm
      exact hm
    | ok _ =>
      unfold instanceOf at hi
      rw [hn] at hi
      exact nomatch hi
  · rw [elabStep_use]
    exact mirrors_mono (fun _ _ ⟨h', hp', hd'⟩ ↦ ⟨h', hp'.trans hp, hd'.trans hd⟩) hm

/-! ## Forms at each depth -/

/-- The elaborations of forms in the domain {name}`Plain` mirror each other and keep
{name}`DeclsOk`. -/
def ElabMirrors (grec : Tree → ModSt → Tree → ModSt) (lrec : ElabK) : Prop :=
  ∀ x f, Plain f → ∀ s st, StRel RegRel ModsRel s st → DeclsOk st →
    Mirrors (fun s a ↦ StRel RegRel ModsRel s a ∧ DeclsOk a)
      (grec (nameTree x) s (sexpTree f)) (lrec x st f)

theorem elabMirrors_zero : ElabMirrors (GebBoot.«Modules.elabAt» (leaf 0)) (elabAt 0) :=
  fun _ _ _ _ _ _ _ ↦ rfl

theorem bare_sortArg (i : ℕ) : Bare (sortArg i) :=
  (bare_node _ _).mpr ⟨fun _ ↦ rfl, fun _ h ↦ absurd h List.not_mem_nil⟩

/-- The elaborations of forms mirror each other one level of nesting further out. -/
theorem elabMirrors_succ {n : ℕ}
    (hm : ElabMirrors (GebBoot.«Modules.elabAt» (leaf n)) (elabAt n))
    (hu : UsesMirror (GebBoot.«Modules.elabAt» (leaf n)) (elabAt n))
    (hg : ∀ pre, KeepsGeneric (elabAt n pre)) :
    ElabMirrors (GebBoot.«Modules.elabAt» (leaf (n + 1))) (elabAt (n + 1)) := by
  intro x f hf s st h hq
  rw [gebElabAt_succ, elabAt_succ]
  refine elabStep_mirrors h hq (fun s' st' hr ↦ emitCtx_of_usesMirror hu hr.1
    (declsOk_congr hr.2.1 hr.2.2 hq)) hg hm (fun _ s' e hs ↦ gebElabAt_fail n _ s' e hs) x f hf
    ?_
  intro kw rest m names ctors scope hkw hrest hne hcl s' st' h' hP hD
  have hq' : DeclsOk st' := declsOk_ext hq hkw hrest hne ⟨ctors, scope, hcl, hP, hD⟩
  refine mirrors_mono (fun _ _ ⟨h'', hp, hd⟩ ↦ ⟨h'', hp.trans hP, hd.trans hD⟩)
    (hu st' s' st' _ _ hq' ⟨h', rfl, rfl⟩ (fun a ha ↦ ?_) fun d hd ↦ ?_)
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    exact bare_sortArg i
  · rw [hD, List.lookup_cons_self, Option.some.injEq] at hd
    rw [← hd, List.length_map, List.length_range]

/-! ## Whether a block is generic -/

/-- The declaration of names in turn keeps whether the block is elaborated at opaque
arguments. -/
theorem declareAll_generic {st st' : ElabState} {es : Visible} (h : declareAll st es = .ok st') :
    st'.generic = st.generic :=
  foldlM_generic (fun _ _ _ h ↦ declare_generic h) h

/-- The emission of a declaration keeps whether the block is elaborated at opaque arguments. -/
theorem emitDecl_generic {lrec : ElabK} (hrec : ∀ pre, KeepsGeneric (lrec pre))
    {st st' : ElabState} {vis : Visible} {kw : SExp} {fl : Ident} {ctor : Ident → Ident}
    {rest : List SExp} (h : emitDecl lrec st vis kw fl ctor rest = .ok st') :
    st'.generic = st.generic := by
  unfold emitDecl at h
  dsimp only at h
  split at h
  · split at h
    · exact emitForm_generic hrec h
    · exact nomatch h
  · split at h
    · split at h
      · exact emitForm_generic hrec h
      · exact nomatch h
    · split at h
      · split at h
        · exact emitForm_generic hrec h
        · exact nomatch h
      · split at h
        · obtain ⟨_, -, h⟩ := bind_ok h
          exact emitForm_generic hrec h
        · exact nomatch h

/-- The instance of a declaration with type parameters keeps whether the block is elaborated at
opaque arguments. -/
theorem instanceOf_generic {lrec : ElabK} (hrec : ∀ pre, KeepsGeneric (lrec pre))
    {st st' : ElabState} {p : Ident} {args : List SExp} (h : instanceOf lrec st p args = .ok st') :
    st'.generic = st.generic := by
  unfold instanceOf at h
  obtain ⟨d, -, h⟩ := bind_ok h
  obtain ⟨st1, h1, h⟩ := bind_ok h
  obtain ⟨st2, h2, h⟩ := bind_ok h
  cases h
  refine (emitDecl_generic hrec h2).trans ((foldlM_generic (fun acc ⟨_, _⟩ c hc ↦ ?_) h1).trans rfl)
  obtain ⟨a, ha, hc⟩ := bind_ok hc
  exact (emitForm_generic hrec hc).trans (declare_generic ha)

theorem ite_ok {α : Type} {c : Prop} [Decidable c] {x y : Elab α} {a : α}
    (h : (if c then x else y) = .ok a) : x = .ok a ∨ y = .ok a := by
  split at h
  · exact .inl h
  · exact .inr h

theorem pure_ok {α : Type} {a b : α} (h : (pure a : Elab α) = .ok b) : a = b := by
  cases h
  rfl

theorem throw_ok {α : Type} {m : String} {a : α} (h : (throw m : Elab α) = .ok a) : False :=
  nomatch h

/-- The elaboration of a declaration keeps whether the block is elaborated at opaque
arguments. -/
theorem elabDecl_generic {lrec : ElabK} (hrec : ∀ pre, KeepsGeneric (lrec pre)) (pre : Ident)
    {st st' : ElabState} {e : SExp} (h : elabDecl lrec pre st e = .ok st') :
    st'.generic = st.generic := by
  unfold elabDecl at h
  dsimp only at h
  repeat' (first
    | exact (throw_ok h).elim
    | exact emitDecl_generic hrec h
    | exact (hrec _ _ _ _ h).trans rfl
    | (refine (fun hw ↦ ?_) (pure_ok h)
       subst hw
       rfl)
    | (obtain ⟨_, h1, h⟩ := bind_ok h
       first
        | refine Eq.trans ?_ (declare_generic h1)
        | refine Eq.trans ?_ (declareAll_generic h1)
        | (refine (fun hw ↦ ?_) (pure_ok h1)
           subst hw)
        | clear h1)
    | dsimp only at h
    | refine (ite_ok h).elim (fun h ↦ ?_) (fun h ↦ ?_)
    | split at h)

/-- The elaboration of a form keeps whether the block is elaborated at opaque arguments, given
that elaborations one level of nesting further do. -/
theorem elabStep_generic {lrec : ElabK} (hrec : ∀ pre, KeepsGeneric (lrec pre)) (pre : Ident) :
    KeepsGeneric (elabStep lrec pre) := by
  intro st e st' h
  unfold elabStep at h
  dsimp only at h
  repeat' (first
    | exact (throw_ok h).elim
    | exact instanceOf_generic hrec h
    | exact elabDecl_generic hrec pre h
    | exact (declareAll_generic h).trans rfl
    | (refine (fun hw ↦ ?_) (pure_ok h)
       subst hw
       rfl)
    | (obtain ⟨_, h1, h⟩ := bind_ok h
       first
        | refine Eq.trans ?_ ((instantiate_generic hrec h1).trans rfl)
        | refine Eq.trans ?_ ((foldlM_generic (hrec _) h1).trans rfl)
        | clear h1)
    | refine (ite_ok h).elim (fun h ↦ ?_) (fun h ↦ ?_)
    | split at h)

/-- The elaboration of a form at any depth keeps whether the block is elaborated at opaque
arguments. -/
theorem elabAt_generic (n : ℕ) : ∀ pre, KeepsGeneric (elabAt n pre) :=
  Nat.rec (motive := fun n ↦ ∀ pre, KeepsGeneric (elabAt n pre))
    (fun _ _ _ _ h ↦ throw_ok h |>.elim) (fun _ ih ↦ elabStep_generic ih) n

/-! ## Every depth -/

/-- At every depth of nesting, the elaboration of a form in the domain {name}`Plain` written in
Geb mirrors {name}`Geb.Kernel.elabAt` and keeps {name}`DeclsOk`, and the elaborations of the uses
of a declaration with type parameters mirror each other. -/
theorem elabAt_mirrors (n : ℕ) :
    ElabMirrors (GebBoot.«Modules.elabAt» (leaf n)) (elabAt n) ∧
      UsesMirror (GebBoot.«Modules.elabAt» (leaf n)) (elabAt n) :=
  Nat.rec (motive := fun n ↦ ElabMirrors (GebBoot.«Modules.elabAt» (leaf n)) (elabAt n) ∧
      UsesMirror (GebBoot.«Modules.elabAt» (leaf n)) (elabAt n))
    ⟨elabMirrors_zero, usesMirror_zero⟩
    (fun n ih ↦ ⟨elabMirrors_succ ih.1 ih.2 (elabAt_generic n), usesMirror_succ ih.2⟩) n

end GebTests.Prototypes.Kernel.ElabMirror

end
