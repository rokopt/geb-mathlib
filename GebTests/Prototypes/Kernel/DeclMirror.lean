/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebTests.Prototypes.Kernel.StateMirror

set_option doc.verso true

/-!
# The elaboration of declarations written in Geb

The elaboration of declarations in the elaboration of modules written in Geb,
{lit}`bootstrap/modules.geb`, in the Lean the bootstrap compiler emits ({lit}`GebBoot`), agrees
with its Lean counterpart in {lit}`Geb/Prototypes/Kernel/Modules.lean`.

## Main definitions

* {lit}`UsesIn` — the S-expressions whose uses name declarations satisfying a predicate.
* {lit}`EmitCtx` — the invariants under which a declaration's forms are emitted.

## Main statements

* {lit}`usesIn_rename` — the uses a renaming writes name the declarations of names declared with
  type parameters.
* {lit}`emitDecl_mirrors` — the emission of a declaration's forms mirrors
  {name}`Geb.Kernel.emitDecl`.
* {lit}`paramFold_mirrors` — the binding of an instance's type parameters mirrors Lean's.
* {lit}`instanceOf_mirrors` — the instance of a declaration with type parameters mirrors
  {name}`Geb.Kernel.instanceOf`.
* {lit}`elabDeclAtom_mirrors` — the elaboration of a declaration without type parameters
  mirrors {name}`Geb.Kernel.elabDecl`.

## Implementation notes

The elaboration of a use is a field of {lit}`EmitCtx`, as it is a parameter of
{name}`Geb.Kernel.emitDecl`, so that the theorems are applied one level of nesting and
instantiation at a time. The arguments of an instance are written by the naming of uses, and so
hold no uses; the binding of its parameters, which Geb writes as the emission of the form as it
is, agrees with Lean's emission of the form there.

## Tags

modules, elaboration, declarations, agreement, mirror
-/

@[expose] public section

namespace GebTests.Prototypes.Kernel.DeclMirror

open Geb Geb.Kernel Document GebTests.Prototypes.Kernel.ModulesMirror
  GebTests.Prototypes.Kernel.SerializeMirror GebTests.Prototypes.Kernel.TrieMirror
  GebTests.Prototypes.Kernel.InstancesMirror GebTests.Prototypes.Kernel.StateMirror
open Geb.Kernel.ModulesTests (sexpTree)
open Geb.FreeTopos.Internal.Encode (encOpt)

/-! ## The uses of a renamed form -/

/-- The S-expressions whose uses name declarations satisfying a predicate: an atom's label over
children has for first child the atom of such a name. -/
def UsesIn (S : Ident → Prop) : SExp → Prop :=
  RoseTree.para fun a ps ↦
    (a.isSome → ∀ d ∈ (ps.map Prod.fst).head?, ∃ q, d = atom q ∧ S q) ∧ ∀ p ∈ ps, p.2

theorem usesIn_node (S : Ident → Prop) (a : Option Ident) (cs : List SExp) :
    UsesIn S (RoseTree.node a cs) ↔
      (a.isSome → ∀ d ∈ cs.head?, ∃ q, d = atom q ∧ S q) ∧ ∀ c ∈ cs, UsesIn S c := by
  unfold UsesIn
  simp only [RoseTree.para_node, List.map_map, Function.comp_def, List.map_id',
    List.forall_mem_map]

attribute [irreducible] UsesIn

theorem usesIn_slist {S : Ident → Prop} {cs : List SExp} (h : ∀ c ∈ cs, UsesIn S c) :
    UsesIn S (slist cs) :=
  (usesIn_node S none cs).mpr ⟨fun h ↦ (nomatch h), h⟩

theorem usesIn_atom (S : Ident → Prop) (s : Ident) : UsesIn S (atom s) :=
  (usesIn_node S (some s) []).mpr ⟨fun _ _ h ↦ (nomatch h), fun _ h ↦ absurd h List.not_mem_nil⟩

theorem usesIn_polyUse {S : Ident → Prop} (fl : Ident) (ref : PolyRef) {args : List SExp}
    (hS : S ref.principal) (h : ∀ c ∈ args, UsesIn S c) : UsesIn S (polyUse fl ref args) := by
  refine (usesIn_node S _ _).mpr ⟨fun _ d hd ↦ ?_, fun c hc ↦ ?_⟩
  · obtain rfl : d = atom ref.principal := (Option.some.inj hd).symm
    exact ⟨_, rfl, hS⟩
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact usesIn_atom S _
    · exact h c hc

theorem usesIn_plain (S : Ident → Prop) : ∀ e : SExp, Plain e → UsesIn S e :=
  RoseTree.ind fun a cs ih h ↦ by
    rw [plain_node] at h
    refine (usesIn_node S a cs).mpr ⟨fun ha d hd ↦ ?_, fun c hc ↦ ih c hc (h.2 c hc)⟩
    obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.mp ha
    rw [h.1 s rfl] at hd
    exact nomatch hd

theorem usesIn_useShape {S : Ident → Prop} : ∀ e : SExp, UsesIn S e → UseShape e :=
  RoseTree.ind fun a cs ih h ↦ by
    rw [usesIn_node] at h
    refine (useShape_node a cs).mpr ⟨fun ha d hd ↦ ?_, fun c hc ↦ ih c hc (h.2 c hc)⟩
    obtain ⟨q, rfl, _⟩ := h.1 ha d hd
    exact ⟨rfl, rfl⟩

theorem usesIn_bare {S : Ident → Prop} (hS : ∀ q, ¬ S q) : ∀ e : SExp, UsesIn S e → Bare e :=
  RoseTree.ind fun a cs ih h ↦ by
    rw [usesIn_node] at h
    refine (bare_node a cs).mpr ⟨fun ha ↦ ?_, fun c hc ↦ ih c hc (h.2 c hc)⟩
    cases cs with
    | nil => rfl
    | cons d ds =>
      obtain ⟨q, _, hq⟩ := h.1 ha d rfl
      exact absurd hq (hS q)

/-- The uses {name}`Geb.Kernel.nameUses` lists name declarations satisfying the predicate the
uses of the form name. -/
theorem nameUses_usesIn {S : Ident → Prop} (A : Abbrs) : ∀ e : SExp, UsesIn S e →
    ∀ u ∈ (nameUses A e).2, ∀ q ∈ u.label, S q :=
  RoseTree.ind fun a cs ih hu ↦ by
    rw [usesIn_node] at hu
    rw [nameUses_node]
    have hcs : ∀ u ∈ (cs.map (nameUses A)).flatMap Prod.snd, ∀ q ∈ u.label, S q := by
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
          obtain ⟨q, rfl, hq⟩ := hu.1 rfl d rfl
          intro q' hq'
          rw [nameUses_atom] at hq'
          obtain rfl := Option.some.inj hq'
          exact hq

theorem usesIn_children {S : Ident → Prop} {e : SExp} (h : UsesIn S e) :
    ∀ c ∈ e.children, UsesIn S c := by
  rw [← RoseTree.node_label_children e, usesIn_node] at h
  exact h.2

theorem usesIn_nil (S : Ident → Prop) : UsesIn S (slist []) :=
  usesIn_slist fun _ h ↦ absurd h List.not_mem_nil

theorem usesIn_letChain {S : Ident → Prop} (bs : List SExp) (hbs : ∀ b ∈ bs, UsesIn S b)
    (body : SExp) (hb : UsesIn S body) : UsesIn S (letChain bs body) := by
  unfold letChain
  revert hbs
  refine List.rec (fun _ ↦ hb) (fun b bs ih h ↦ ?_) bs
  rw [List.foldr_cons]
  have hrest := ih fun c hc ↦ h c (List.mem_cons_of_mem _ hc)
  have hbc := usesIn_children (h b List.mem_cons_self)
  split
  · rename_i x A e _ hc
    split
    · refine usesIn_slist fun c hc' ↦ ?_
      rw [hc] at hbc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl | rfl | rfl
      · exact usesIn_atom S _
      · exact hbc _ List.mem_cons_self
      · exact hbc _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact hbc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact hrest
    · exact usesIn_nil S
  · exact usesIn_nil S

theorem foldlM_usesIn {S : Ident → Prop} (F : SExp → SExp → Option SExp)
    (hF : ∀ tail c, UsesIn S tail → UsesIn S c → ∀ t, F tail c = some t → UsesIn S t) :
    ∀ cs : List SExp, (∀ c ∈ cs, UsesIn S c) → ∀ tail, UsesIn S tail →
      UsesIn S ((cs.foldlM F tail).getD (slist [])) := by
  intro cs
  refine List.rec (fun _ _ ht ↦ ht) (fun c cs ih hcs tail ht ↦ ?_) cs
  rw [List.foldlM_cons]
  cases hc : F tail c with
  | none => exact usesIn_nil S
  | some t =>
    exact ih (fun c' hc' ↦ hcs c' (List.mem_cons_of_mem _ hc')) t
      (hF tail c ht (hcs c List.mem_cons_self) t hc)

theorem usesIn_condChain {S : Ident → Prop} (cs : List SExp) (hcs : ∀ c ∈ cs, UsesIn S c) :
    UsesIn S (condChain cs) := by
  unfold condChain
  have hr : ∀ c ∈ cs.reverse, UsesIn S c := fun c hc ↦ hcs c (List.mem_reverse.mp hc)
  revert hr
  generalize cs.reverse = rs
  intro hr
  split
  · rename_i c rest
    have hc := usesIn_children (hr c List.mem_cons_self)
    split
    · rename_i k body _ hch
      rw [hch] at hc
      split
      · refine foldlM_usesIn _ (fun tail c ht hc' t h ↦ ?_) rest
          (fun c' h' ↦ hr c' (List.mem_cons_of_mem _ h')) body
          (hc body (List.mem_cons_of_mem _ List.mem_cons_self))
        have hcc := usesIn_children hc'
        split at h
        · rename_i p b _ hpb
          rw [hpb] at hcc
          split at h
          · exact nomatch h
          · obtain rfl := Option.some.inj h
            refine usesIn_slist fun x hx ↦ ?_
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact usesIn_atom S _
            · exact hcc _ List.mem_cons_self
            · exact hcc _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · exact ht
        · exact nomatch h
      · exact usesIn_nil S
    · exact usesIn_nil S
  · exact usesIn_nil S

/-- The names of the declarations that names declared with type parameters denote. -/
def Principal (P : Polys) (q : Ident) : Prop := ∃ n ref, P.lookup n = some ref ∧ ref.principal = q

theorem principal_of_polyOf {V : Visible} {P : Polys} {e : SExp} {fl : Ident} {ref : PolyRef}
    (h : (e.label.bind fun s ↦ (P.lookup (flat V s)).map fun ref ↦ (flat V s, ref)) =
      some (fl, ref)) : Principal P ref.principal := by
  cases hl : e.label with
  | none => rw [hl] at h; exact nomatch h
  | some s =>
    rw [hl, Option.bind_some] at h
    cases hq : P.lookup (flat V s) with
    | none => rw [hq] at h; exact nomatch h
    | some ref' =>
      rw [hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact ⟨_, _, hq, rfl⟩

theorem usesIn_localAtom {S : Ident → Prop} {x : SExp} (h : UsesIn S x) :
    UsesIn S (localAtom x) := by
  unfold localAtom
  cases x.label with
  | none => exact h
  | some s => exact usesIn_atom S _

/-- The children of a node renamed, with their renamings in each role: plain, and renamed in
each role with uses naming declarations satisfying a predicate. -/
def Good (S : Ident → Prop) (rs : List (SExp × (Role → List Ident → SExp))) : Prop :=
  ∀ p ∈ rs, Plain p.1 ∧ ∀ r b, UsesIn S (p.2 r b)

theorem good_head {S : Ident → Prop} {x : SExp} {f : Role → List Ident → SExp}
    {rs : List (SExp × (Role → List Ident → SExp))} (h : Good S ((x, f) :: rs)) : Plain x :=
  (h _ List.mem_cons_self).1

theorem good_head_f {S : Ident → Prop} {x : SExp} {f : Role → List Ident → SExp}
    {rs : List (SExp × (Role → List Ident → SExp))} (h : Good S ((x, f) :: rs)) (r : Role)
    (b : List Ident) : UsesIn S (f r b) :=
  (h _ List.mem_cons_self).2 r b

theorem good_tail {S : Ident → Prop} {p : SExp × (Role → List Ident → SExp)}
    {rs : List (SExp × (Role → List Ident → SExp))} (h : Good S (p :: rs)) : Good S rs :=
  fun q hq ↦ h q (List.mem_cons_of_mem _ hq)

theorem good_take {S : Ident → Prop} {rs : List (SExp × (Role → List Ident → SExp))}
    (h : Good S rs) (n : ℕ) : Good S (rs.take n) :=
  fun q hq ↦ h q (List.mem_of_mem_take hq)

theorem good_drop {S : Ident → Prop} {rs : List (SExp × (Role → List Ident → SExp))}
    (h : Good S rs) (n : ℕ) : Good S (rs.drop n) :=
  fun q hq ↦ h q (List.mem_of_mem_drop hq)

theorem good_map {S : Ident → Prop} {rs : List (SExp × (Role → List Ident → SExp))}
    (h : Good S rs) (r : Role) (b : List Ident) : ∀ x ∈ rs.map (·.2 r b), UsesIn S x := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact (h p hp).2 r b

theorem good_vars {S : Ident → Prop} {rs : List (SExp × (Role → List Ident → SExp))}
    (h : Good S rs) : ∀ x ∈ rs.map (fun p ↦
      if (isKw p.1 "&" || isKw p.1 "_") = true then p.1 else localAtom p.1), UsesIn S x := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  have := usesIn_plain S _ (h p hp).1
  split
  · exact this
  · exact usesIn_localAtom this

theorem good_letBindings {S : Ident → Prop} (rs : List (SExp × (Role → List Ident → SExp)))
    (h : Good S rs) (b : List Ident) : ∀ x ∈ (rs.foldl (fun acc p ↦
      (((RoseTree.children p.1).head?.bind fun x ↦ x.label).toList ++ acc.1,
        p.2 Role.letBinding acc.1 :: acc.2)) (b, [])).2.reverse, UsesIn S x := by
  suffices ∀ (rs : List (SExp × (Role → List Ident → SExp))), Good S rs →
      ∀ (acc : List Ident × List SExp), (∀ x ∈ acc.2, UsesIn S x) →
      ∀ x ∈ (rs.foldl (fun acc p ↦
        (((RoseTree.children p.1).head?.bind fun x ↦ x.label).toList ++ acc.1,
          p.2 Role.letBinding acc.1 :: acc.2)) acc).2, UsesIn S x from
    fun x hx ↦ this rs h (b, []) (fun _ h ↦ absurd h List.not_mem_nil) x (List.mem_reverse.mp hx)
  intro rs
  refine List.rec (fun _ _ hacc ↦ hacc) (fun p rs ih h acc hacc ↦ ?_) rs
  rw [List.foldl_cons]
  refine ih (good_tail h) _ fun x hx ↦ ?_
  rcases List.mem_cons.mp hx with rfl | hx
  · exact (h p List.mem_cons_self).2 _ _
  · exact hacc x hx

theorem good_intro {S : Ident → Prop} {rs : List (SExp × (Role → List Ident → SExp))}
    (h : ∀ p ∈ rs, Plain p.1 ∧ ∀ r b, UsesIn S (p.2 r b)) : Good S rs := h

attribute [irreducible] Good

theorem all_cons {S : Ident → Prop} {x : SExp} {cs : List SExp} (hx : UsesIn S x)
    (hcs : ∀ c ∈ cs, UsesIn S c) : ∀ c ∈ x :: cs, UsesIn S c := fun c hc ↦ by
  rcases List.mem_cons.mp hc with rfl | hc
  · exact hx
  · exact hcs c hc

theorem all_nil (S : Ident → Prop) : ∀ c ∈ ([] : List SExp), UsesIn S c :=
  fun _ h ↦ absurd h List.not_mem_nil

theorem usesIn_ite {S : Ident → Prop} {c : Prop} [Decidable c] {x y : SExp} (hx : UsesIn S x)
    (hy : UsesIn S y) : UsesIn S (if c then x else y) := by
  split
  · exact hx
  · exact hy

theorem principal_of_polyOf' {V : Visible} {P : Polys} {e : SExp} {fl : Ident} {ref : PolyRef}
    (c : Prop) [Decidable c]
    (h : (if c then none else e.label.bind fun s ↦
      (P.lookup (flat V s)).map fun ref ↦ (flat V s, ref)) = some (fl, ref)) :
    Principal P ref.principal := by
  split at h
  · exact nomatch h
  · exact principal_of_polyOf h

set_option hygiene false in
/-- Closes a goal that a list of renamed children is good, from {lit}`hrs`. -/
local macro "good_tac" : tactic => `(tactic|
  solve_by_elim (maxDepth := 8) only [hrs, good_tail, good_take, good_drop])

set_option hygiene false in
/-- Closes a goal that an element of a renamed node's list has uses naming declarations. -/
local macro "elem_tac" : tactic => `(tactic| first
  | exact usesIn_atom _ _
  | exact usesIn_plain _ _ (good_head (by good_tac))
  | exact usesIn_localAtom (usesIn_plain _ _ (good_head (by good_tac)))
  | exact good_head_f (by good_tac) _ _
  | exact usesIn_polyUse _ _ (principal_of_polyOf (by assumption)) (all_nil _)
  | exact usesIn_polyUse _ _ (principal_of_polyOf (by assumption)) (good_map (by good_tac) _ _)
  | exact usesIn_polyUse _ _ (principal_of_polyOf' _ (by assumption)) (good_map (by good_tac) _ _)
  | exact usesIn_letChain _ (usesIn_children (good_head_f (by good_tac) _ _)) _
      (good_head_f (by good_tac) _ _)
  | exact usesIn_condChain _ (good_map (by good_tac) _ _))

set_option hygiene false in
/-- Closes a goal that the elements of a renamed node's list have uses naming declarations. -/
local macro "list_tac" : tactic => `(tactic| repeat (first
  | exact all_nil _
  | exact good_map (by good_tac) _ _
  | exact good_vars (by good_tac)
  | exact good_letBindings _ hrs _
  | (refine all_cons ?_ ?_; elem_tac)))

theorem usesIn_renameStep (V : Visible) (P : Polys) (a : Option Ident)
    (rs : List (SExp × (Role → List Ident → SExp))) (hrs : Good (Principal P) rs)
    (horig : Plain (RoseTree.node a (rs.map Prod.fst))) (r : Role) (b : List Ident) :
    UsesIn (Principal P) (renameStep V P a rs r b) := by
  have hO : UsesIn (Principal P) (RoseTree.node a (rs.map Prod.fst)) := usesIn_plain _ _ horig
  unfold renameStep
  cases r <;> cases a <;> dsimp only
  all_goals (repeat' (first | apply usesIn_ite | split))
  all_goals first
    | exact hO
    | elem_tac
    | exact usesIn_slist (by list_tac)

/-- The uses a renaming writes name the declarations of names declared with type parameters. -/
theorem usesIn_rename (V : Visible) (P : Polys) :
    ∀ c : SExp, Plain c → ∀ r b, UsesIn (Principal P) (rename V P c r b) :=
  RoseTree.ind fun a cs ih hc r b ↦ by
    rw [rename_node]
    have hcs := ((plain_node _ _).mp hc).2
    refine usesIn_renameStep V P a _ (good_intro fun p hp ↦ ?_) ?_ r b
    · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hp
      exact ⟨hcs c hc', ih c hc' (hcs c hc')⟩
    · simp only [List.map_map, Function.comp_def, List.map_id']
      exact hc

theorem usesIn_mono {S T : Ident → Prop} (hST : ∀ q, S q → T q) :
    ∀ e : SExp, UsesIn S e → UsesIn T e :=
  RoseTree.ind fun a cs ih h ↦ by
    rw [usesIn_node] at h ⊢
    refine ⟨fun ha d hd ↦ ?_, fun c hc ↦ ih c hc (h.2 c hc)⟩
    obtain ⟨q, rfl, hq⟩ := h.1 ha d hd
    exact ⟨q, rfl, hST q hq⟩

theorem usesIn_of_bare (S : Ident → Prop) : ∀ e : SExp, Bare e → UsesIn S e :=
  RoseTree.ind fun a cs ih h ↦ by
    rw [bare_node] at h
    refine (usesIn_node S a cs).mpr ⟨fun ha d hd ↦ ?_, fun c hc ↦ ih c hc (h.2 c hc)⟩
    rw [h.1 ha] at hd
    exact nomatch hd

/-! ## Emitting forms whose uses name declarations -/

/-- The names that a state's declarations with type parameters declare: a declaration with as
many parameters as the name's entry has. -/
def Declared (st : ElabState) (q : Ident) : Prop :=
  ∃ d, st.decls.lookup q = some d ∧ (st.polys.lookup q).map (·.arity) = some d.params.length

/-- The emission of a form written in Geb mirrors {name}`Geb.Kernel.emitForm`, where the form's
uses name declarations, given elaborations of uses that mirror each other. -/
theorem emitForm_mirrors' {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} (grec : Tree → ModSt → Tree → ModSt) (lrec : ElabK)
    {s : ModSt} {st : ElabState} (h : StRel RR MR s st)
    (hrec : ∀ s' st' p args, UseRel RR MR st s' st' → (∀ a ∈ args, Bare a) →
      (∀ d, st.decls.lookup p = some d → d.params.length = args.length) →
      Mirrors (UseRel RR MR st)
        (grec (Const.node (leaf 0) []) s' (useTree (RoseTree.node (some p) args)))
        (lrec [] st' (RoseTree.node (some p) args)))
    (hAB : ∀ q ∈ st.abbrs, Bare q.2) (form : SExp) (hU : UsesIn (Declared st) form)
    (mem : List Member) :
    Mirrors (UseRel RR MR st)
      (GebBoot.«Modules.emitForm» grec s (outTree form) ((mem.map memTree).reverse))
      (emitForm lrec st form mem) := by
  refine emitForm_mirrors grec lrec h hrec hAB form (usesIn_useShape form hU)
    (fun u hu p hp ↦ ?_) (fun h0 ↦ usesIn_bare (fun q ⟨d, _, hq⟩ ↦ ?_) form hU) mem
  · obtain ⟨d, hd, hq⟩ := nameUses_usesIn st.abbrs form hU u hu p hp
    rw [hd, hq]
    rfl
  · rw [h0 q] at hq
    exact nomatch hq

/-! ## Emitting declarations -/

/-- What the emission of a form needs of the states, given relations of the registries of
modules and of the modules elaborated and the elaborations of uses one level of nesting further
in: the states are related, the elaborations of uses mirror each other, the type abbreviations
have no uses, and each name declared with type parameters denotes a declaration. -/
structure EmitCtx (RR : Tree → List (Ident × ModDef) → Prop)
    (MR : List Tree → List ModNode → Prop) (grec : Tree → ModSt → Tree → ModSt) (lrec : ElabK)
    (s : ModSt) (st : ElabState) : Prop where
  /-- The states are related. -/
  rel : StRel RR MR s st
  /-- The elaborations of uses mirror each other. -/
  uses : ∀ s' st' p args, UseRel RR MR st s' st' → (∀ a ∈ args, Bare a) →
    (∀ d, st.decls.lookup p = some d → d.params.length = args.length) →
    Mirrors (UseRel RR MR st)
      (grec (Const.node (leaf 0) []) s' (useTree (RoseTree.node (some p) args)))
      (lrec [] st' (RoseTree.node (some p) args))
  /-- The type abbreviations have no uses. -/
  abbrs : ∀ q ∈ st.abbrs, Bare q.2
  /-- Each name declared with type parameters denotes a declaration. -/
  declared : ∀ q, Principal st.polys q → Declared st q

theorem rename_tree {vis pl : Tree} {V : Visible} {P : Polys} (hV : VisRel vis V)
    (hP : PolyRel pl P) (c : SExp) (hc : Plain c)
    (r : Role) (hr : r ≠ .letBindings) (b : List Ident) :
    GebBoot.«Modules.rename» vis pl (sexpTree c) (leaf (roleNum r)) (b.map nameTree) =
      outTree (rename V P c r b) := by
  rw [rename_renG]
  exact agree_renG hV hP c hc r b fun h ↦ absurd h hr

theorem declForm_eq (kw : SExp) (hkw : Plain kw) (fl : Ident) (body : List SExp) :
    GebBoot.«Modules.mkList» (sexpTree kw :: GebBoot.«Modules.atomOf» (nameTree fl) ::
      body.map outTree) = outTree (slist (kw :: atom fl :: body)) := by
  rw [← mkList_eq, List.map_cons, List.map_cons, outTree_plain kw hkw, atomOf_eq]

theorem usesIn_declForm {S : Ident → Prop} (kw : SExp) (hkw : Plain kw) (fl : Ident)
    {body : List SExp} (hb : ∀ c ∈ body, UsesIn S c) : UsesIn S (slist (kw :: atom fl :: body)) :=
  usesIn_slist (all_cons (usesIn_plain S kw hkw) (all_cons (usesIn_atom S fl) hb))

theorem usesIn_rename' {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {grec : Tree → ModSt → Tree → ModSt} {lrec : ElabK}
    {s : ModSt} {st : ElabState} (hc : EmitCtx RR MR grec lrec s st) (V : Visible) (c : SExp)
    (hp : Plain c) (r : Role) (b : List Ident) : UsesIn (Declared st) (rename V st.polys c r b) :=
  usesIn_mono hc.declared _ (usesIn_rename V st.polys c hp r b)

theorem kwDef_eq : GebBoot.«Reader.kwDef» = nameTree "def".toList := rfl
theorem kwDeftype_eq : GebBoot.«Reader.kwDeftype» = nameTree "deftype".toList := rfl
theorem kwDefnum_eq : GebBoot.«Reader.kwDefnum» = nameTree "defnum".toList := rfl
theorem kwDefn_eq : GebBoot.«Datatype.kwDefn» = nameTree "defn".toList := rfl
theorem kwData_eq : GebBoot.«Datatype.kwData» = nameTree "data".toList := rfl

theorem memberDecl_eq (fl : Ident) :
    GebBoot.«Prelude.single» (GebBoot.«Modules.memberDecl» (nameTree fl)) =
      ([Member.decl fl].map memTree).reverse := rfl

/-- The test written in Geb of a datatype's constructor: a list that an atom begins. -/
def ctorTest (x : Tree) : Tree :=
  if (GebBoot.«Reader.isList» x).label ≠ 0 then
    if (GebBoot.«Reader.nonEmpty» (Const.children x)).label ≠ 0 then
      GebBoot.«Reader.isAtom» (Const.child x (leaf 0))
    else leaf 0
  else leaf 0

theorem ctorsOk_eq (xs : List Tree) :
    GebBoot.«Modules.ctorsOk» xs =
      Const.foldr (fun x r ↦ GebBoot.«Prelude.and» (ctorTest x) r) (leaf 1) xs := rfl

/-- One constructor read by {name}`Geb.Kernel.ctorsOf`. -/
def ctorStep (c : SExp) : Elab (Ident × List SExp) :=
  match c.children with
  | n :: fs => need (n.label.map fun cn ↦ (cn, fs)) otherForm
  | [] => throw otherForm

theorem ctorsOf_eq (cs : List SExp) : ctorsOf cs = cs.mapM ctorStep := rfl

/-- The S-expression of a constructor with its fields. -/
def ctorSExp (p : Ident × List SExp) : SExp := slist (atom p.1 :: p.2)

theorem ctor_cases (c : SExp) (hc : Plain c) :
    (∃ p, c = ctorSExp p ∧ ctorTest (sexpTree c) = leaf 1 ∧ ctorStep c = .ok p) ∨
      (ctorTest (sexpTree c) = leaf 0 ∧ ∃ e, ctorStep c = .error e) := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, c = RoseTree.node a cs :=
    ⟨c.label, c.children, (RoseTree.node_label_children c).symm⟩
  rw [plain_node] at hc
  unfold ctorTest ctorStep
  rw [isList_sexpTree, RoseTree.label_node, RoseTree.children_node, ite_ofBool]
  cases a with
  | some s =>
    obtain rfl := hc.1 s rfl
    exact Or.inr ⟨rfl, _, rfl⟩
  | none =>
    simp only [Option.isNone_none, ↓reduceIte]
    rw [← slist, sexpTree_slist, children_mk, nonEmpty_eq, ite_ofBool]
    cases cs with
    | nil => exact Or.inr ⟨rfl, _, rfl⟩
    | cons n fs =>
      simp only [List.map_cons, List.isEmpty_cons, Bool.not_false, ↓reduceIte]
      rw [child_eq, RoseTree.children_node, label_leaf, List.getD_cons_zero, isAtom_sexpTree]
      obtain ⟨b, ds, rfl⟩ : ∃ b ds, n = RoseTree.node b ds :=
        ⟨n.label, n.children, (RoseTree.node_label_children n).symm⟩
      have hn := (plain_node _ _).mp (hc.2 _ List.mem_cons_self)
      cases b with
      | none => exact Or.inr ⟨rfl, _, rfl⟩
      | some cn =>
        obtain rfl := hn.1 cn rfl
        exact Or.inl ⟨(cn, fs), rfl, rfl, rfl⟩

theorem ctors_cases : ∀ rest : List SExp, (∀ c ∈ rest, Plain c) →
    (∃ cs, ctorsOf rest = .ok cs ∧ rest = cs.map ctorSExp ∧
      GebBoot.«Modules.ctorsOk» (rest.map sexpTree) = leaf 1) ∨
    ((∃ e, ctorsOf rest = .error e) ∧ GebBoot.«Modules.ctorsOk» (rest.map sexpTree) = leaf 0) := by
  intro rest
  rw [ctorsOf_eq, ctorsOk_eq, Const.foldr]
  refine List.rec (fun _ ↦ Or.inl ⟨[], rfl, rfl, rfl⟩) (fun c rest ih h ↦ ?_) rest
  rw [List.mapM_cons, List.map_cons, List.foldr_cons]
  rcases ctor_cases c (h c List.mem_cons_self) with ⟨p, rfl, ht, hs⟩ | ⟨ht, e, hs⟩
  · rw [ht, hs]
    rcases ih fun c hc ↦ h c (List.mem_cons_of_mem _ hc) with ⟨cs, hcs, hr, hk⟩ | ⟨⟨e, he⟩, hk⟩
    · rw [hcs, hk]
      exact Or.inl ⟨p :: cs, rfl, by rw [hr]; rfl, rfl⟩
    · rw [he, hk]
      exact Or.inr ⟨⟨e, rfl⟩, rfl⟩
  · rw [ht, hs]
    exact Or.inr ⟨⟨e, rfl⟩, rfl⟩

theorem plain_fields {p : Ident × List SExp} (h : Plain (ctorSExp p)) : ∀ f ∈ p.2, Plain f :=
  fun f hf ↦ ((plain_node _ _).mp h).2 f (List.mem_cons_of_mem _ hf)

theorem ctorForms_eq {vis pl : Tree} {V : Visible} {P : Polys}
    (hren0 : ∀ c, Plain c → GebBoot.«Modules.rename» vis pl (sexpTree c) (leaf 1) [] =
      outTree (rename V P c .type []))
    (ctor : Tree → Tree) (lctor : Ident → Ident)
    (hctor : ∀ c, ctor (nameTree c) = nameTree (lctor c))
    (cs : List (Ident × List SExp)) (hcs : ∀ p ∈ cs, Plain (ctorSExp p)) :
    Const.foldr (fun x acc ↦ GebBoot.«Modules.mkList»
        (GebBoot.«Modules.atomOf» (ctor (GebBoot.«Reader.nameOf» (Const.child x (leaf 0)))) ::
          Const.foldr (fun y acc' ↦ GebBoot.«Modules.rename» vis pl y (leaf 1) [] :: acc') []
            (GebBoot.«Prelude.drop» (leaf 1) (Const.children x))) :: acc) []
      ((cs.map ctorSExp).map sexpTree) =
      (cs.map fun p ↦ slist (atom (lctor p.1) :: p.2.map fun f ↦ rename V P f .type [])).map
        outTree := by
  rw [Const.foldr]
  revert hcs
  refine List.rec (fun _ ↦ rfl) (fun p cs ih hcs ↦ ?_) cs
  rw [List.map_cons, List.map_cons, List.foldr_cons,
    ih fun q hq ↦ hcs q (List.mem_cons_of_mem _ hq), List.map_cons, List.map_cons]
  congr 1
  have hf := plain_fields (hcs p List.mem_cons_self)
  rw [ctorSExp, sexpTree_slist, children_mk, child_eq, RoseTree.children_node, label_leaf,
    List.map_cons, List.getD_cons_zero, nameOf_atom, hctor, atomOf_eq, drop_eq, List.drop_one,
    List.tail_cons, ← mkList_eq, List.map_cons, Const.foldr, List.foldr_map]
  congr 2
  revert hf
  refine List.rec (fun _ ↦ rfl) (fun f fs ihf hfs ↦ ?_) p.2
  rw [List.foldr_cons, ihf fun g hg ↦ hfs g (List.mem_cons_of_mem _ hg),
    hren0 f (hfs f List.mem_cons_self), List.map_cons, List.map_cons]

theorem ctorMems_eq (ctor : Tree → Tree) (lctor : Ident → Ident)
    (hctor : ∀ c, ctor (nameTree c) = nameTree (lctor c)) (cs : List (Ident × List SExp)) :
    Const.foldr (fun x acc ↦ GebBoot.«Modules.memberDecl»
        (ctor (GebBoot.«Reader.nameOf» (Const.child x (leaf 0)))) :: acc) []
      ((cs.map ctorSExp).map sexpTree) =
      (cs.map fun p ↦ Member.decl (lctor p.1)).map memTree := by
  rw [Const.foldr]
  refine List.rec rfl (fun p cs ih ↦ ?_) cs
  rw [List.map_cons, List.map_cons, List.foldr_cons, ih, List.map_cons, List.map_cons, ctorSExp,
    sexpTree_slist, child_eq, RoseTree.children_node, label_leaf, List.map_cons,
    List.getD_cons_zero, nameOf_atom, hctor]
  rfl

/-- The emission of a declaration's forms written in Geb mirrors {name}`Geb.Kernel.emitDecl`. -/
theorem emitDecl_mirrors {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {grec : Tree → ModSt → Tree → ModSt} {lrec : ElabK}
    {s : ModSt} {st : ElabState} (hc : EmitCtx RR MR grec lrec s st) {vis : Tree} {V : Visible}
    (hV : VisRel vis V) (kw : SExp) (hkw : Plain kw) (fl : Ident) (ctor : Tree → Tree)
    (lctor : Ident → Ident) (hctor : ∀ c, ctor (nameTree c) = nameTree (lctor c))
    (rest : List SExp) (hrest : ∀ c ∈ rest, Plain c) :
    Mirrors (UseRel RR MR st)
      (GebBoot.«Modules.emitDecl» grec s vis (sexpTree kw) (nameTree fl) ctor
        (rest.map sexpTree))
      (emitDecl lrec st V kw fl lctor rest) := by
  have hP : PolyRel (GebBoot.«Modules.stPolys» s) st.polys := hc.rel.px.polys
  have hren := rename_tree hV hP
  unfold GebBoot.«Modules.emitDecl» emitDecl
  simp only [kwDef_eq, kwDeftype_eq, kwDefnum_eq, kwDefn_eq, kwData_eq, named_eq, or_ofBool,
    ite_ofBool, length_eq, List.length_map, eq_ofBool]
  have hren0 : ∀ c, Plain c → ∀ r, r ≠ Role.letBindings →
      GebBoot.«Modules.rename» vis (GebBoot.«Modules.stPolys» s) (sexpTree c)
        (leaf (roleNum r)) [] = outTree (rename V st.polys c r []) :=
    fun c hc r hr ↦ hren c hc r hr []
  have emit := fun (form : SExp) (hU : UsesIn (Declared st) form) (mem : List Member) ↦
    emitForm_mirrors' grec lrec hc.rel hc.uses hc.abbrs form hU mem
  have hU := usesIn_rename' hc V
  cases hdef : isKw kw "def"
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hdt : (isKw kw "deftype" || isKw kw "defnum")
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hdn : isKw kw "defn"
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hda : isKw kw "data"
        · rfl
        · simp only [↓reduceIte]
          rcases ctors_cases rest hrest with ⟨cs, hcs, rfl, hk⟩ | ⟨⟨e, he⟩, hk⟩
          · have hp : ∀ p ∈ cs, Plain (ctorSExp p) := fun p hp ↦ hrest _ (List.mem_map_of_mem hp)
            rw [hk, label_leaf, ite_eq_left_of_eq_true _ _ (eq_true Nat.one_ne_zero),
              ctorForms_eq (fun c hc ↦ hren0 c hc .type nofun) ctor lctor hctor cs hp,
              ctorMems_eq ctor lctor hctor, reverse_eq, hcs]
            have hb : ∀ x ∈ cs.map fun p ↦
                slist (atom (lctor p.1) :: p.2.map fun f ↦ rename V st.polys f .type []),
                UsesIn (Declared st) x := by
              intro x hx
              obtain ⟨p, hpc, rfl⟩ := List.mem_map.mp hx
              refine usesIn_slist (all_cons (usesIn_atom _ _) fun y hy ↦ ?_)
              obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
              exact hU f (plain_fields (hp p hpc) f hf) .type []
            have := emit _ (usesIn_declForm kw hkw fl hb)
              (cs.map fun p ↦ Member.decl (lctor p.1))
            rw [← declForm_eq kw hkw fl] at this
            exact this
          · rw [hk, he]
            rfl
      · simp only [↓reduceIte]
        rcases rest with _ | ⟨ps, _ | ⟨res, _ | ⟨b, _ | ⟨x, r⟩⟩⟩⟩
        · rfl
        · rfl
        · rfl
        · have hps := hrest ps List.mem_cons_self
          have hres := hrest res (List.mem_cons_of_mem _ List.mem_cons_self)
          have hb := hrest b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          simp only [List.map_cons, List.map_nil, at_eq, List.getD_cons_zero,
            List.getD_cons_succ]
          rw [boundBy_eq ps hps, show (0 : ℕ) = roleNum .term from rfl,
            show (1 : ℕ) = roleNum .type from rfl, show (3 : ℕ) = roleNum .binders from rfl,
            hren0 ps hps .binders nofun, hren0 res hres .type nofun, hren b hb .term nofun]
          have := emit _ (usesIn_declForm kw hkw fl (all_cons (hU ps hps .binders [])
            (all_cons (hU res hres .type []) (all_cons (hU b hb .term (boundBy ps)) (all_nil _)))))
            [.decl fl]
          rw [← declForm_eq kw hkw fl] at this
          exact this
        · rfl
    · simp only [↓reduceIte]
      rcases rest with _ | ⟨b, _ | ⟨c, r⟩⟩
      · rfl
      · have hb := hrest b List.mem_cons_self
        rw [List.map_cons, List.map_nil, at_eq, List.getD_cons_zero,
          show (1 : ℕ) = roleNum .type from rfl, hren0 b hb .type nofun]
        have := emit _ (usesIn_declForm kw hkw fl (all_cons (hU b hb .type []) (all_nil _))) []
        rw [← declForm_eq kw hkw fl] at this
        exact this
      · rfl
  · simp only [↓reduceIte]
    rcases rest with _ | ⟨b, _ | ⟨c, r⟩⟩
    · rfl
    · have hb := hrest b List.mem_cons_self
      rw [List.map_cons, List.map_nil, at_eq, List.getD_cons_zero,
        show (0 : ℕ) = roleNum .term from rfl, hren0 b hb .term nofun]
      have := emit _ (usesIn_declForm kw hkw fl (all_cons (hU b hb .term []) (all_nil _)))
        [.decl fl]
      rw [← declForm_eq kw hkw fl] at this
      exact this
    · rfl

/-! ## Instances -/

/-- A fold written in Geb over a list, in continuation-passing style with an index into a second
list, is the left fold over the lists zipped, where the second is no shorter. -/
theorem foldr_zip {σ : Type} (F : σ → Tree → Tree → σ) (args : List Tree) :
    ∀ (ps : List Tree) (j : ℕ) (acc : σ), ps.length + j ≤ args.length →
    Const.foldr (fun p (k : Tree → σ → σ) i acc ↦
        k (Const.add i (leaf 1)) (F acc p (GebBoot.«Prelude.at» args i)))
      (fun _ acc ↦ acc) ps (leaf j) acc =
      (ps.zip (args.drop j)).foldl (fun acc q ↦ F acc q.1 q.2) acc := by
  intro ps
  rw [Const.foldr]
  refine List.rec (fun _ _ _ ↦ rfl) (fun p ps ih j acc hl ↦ ?_) ps
  rw [List.length_cons] at hl
  obtain ⟨a, rest, hd⟩ : ∃ a rest, args.drop j = a :: rest := by
    cases h : args.drop j with
    | nil =>
      rw [List.drop_eq_nil_iff] at h
      exfalso
      omega
    | cons a rest => exact ⟨a, rest, rfl⟩
  have ha : args.getD j (leaf 0) = a := by
    rw [List.getD_eq_getElem?_getD, ← List.head?_drop, hd]
    rfl
  have hr : args.drop (j + 1) = rest := by
    rw [← List.drop_drop, hd]
    rfl
  rw [List.foldr_cons, show Const.add (leaf j) (leaf 1) = leaf (j + 1) from rfl, at_eq, ha,
    ih (j + 1) _ (by omega), hr, hd, List.zip_cons_cons,
    List.foldl_cons]

/-- A form with no uses is emitted as it is. -/
theorem emitForm_bare (rec : ElabK) (st : ElabState) (f : SExp) (hf : Bare f)
    (mem : List Member) : emitForm rec st f mem = .ok (emitted st f mem) := by
  rw [emitForm_lean, nameUses_bare st.abbrs f hf]
  rfl

/-- A name under a prefix written in Geb is {name}`Geb.Kernel.qualify`'s. -/
theorem qualify_eq (pre s : Ident) :
    GebBoot.«Modules.qualify» (nameTree pre) (nameTree s) = nameTree (qualify pre s) := by
  unfold GebBoot.«Modules.qualify» qualify
  rw [nameTree, Const.children, RoseTree.children_node, nonEmpty_eq, List.isEmpty_map]
  cases pre with
  | nil => rfl
  | cons c cs =>
    unfold GebBoot.«Modules.nameCat»
    rw [ite_ofBool]
    simp only [List.isEmpty_cons, Bool.not_false, ite_true, Const.children,
      RoseTree.children_node, append_eq]
    rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), nameTree, nameTree,
      List.map_append, List.map_cons, RoseTree.children_node]
    rfl

/-- A type parameter's form at an argument, as an instance writes it. -/
def paramForm (fl : Ident) (A : SExp) : SExp := slist [atom "deftype".toList, atom fl, A]

theorem bare_paramForm (fl : Ident) (A : SExp) (hA : Bare A) : Bare (paramForm fl A) := by
  refine (bare_node _ _).mpr ⟨fun h ↦ (nomatch h), fun c hc ↦ ?_⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · exact (bare_node _ _).mpr ⟨fun _ ↦ rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · exact (bare_node _ _).mpr ⟨fun _ ↦ rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · exact hA
  · exact absurd hc List.not_mem_nil

theorem paramForm_eq (fl : Ident) (A : SExp) :
    GebBoot.«Modules.mkList» (GebBoot.«Modules.aDeftypeM» :: GebBoot.«Modules.atomOf» (nameTree fl)
      :: GebBoot.«Prelude.single» (sexpTree A)) = sexpTree (paramForm fl A) := by
  rw [paramForm, sexpTree_slist, atomOf_eq, outTree_atom]
  rfl

/-- One type parameter bound at an instance written in Geb mirrors Lean's, where the argument
has no uses. -/
theorem paramStep_mirrors {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} (lrec : ElabK) {s : ModSt} {st : ElabState}
    (h : StRel RR MR s st) (inst p : Ident) (A : SExp) (hA : Bare A) :
    Mirrors (StRel RR MR)
      (GebBoot.«Modules.emitRaw» (GebBoot.«Modules.declare» s (nameTree p)
          (GebBoot.«Modules.qualify» (nameTree inst) (nameTree p)))
        (GebBoot.«Modules.mkList» (GebBoot.«Modules.aDeftypeM» ::
          GebBoot.«Modules.atomOf» (GebBoot.«Modules.qualify» (nameTree inst) (nameTree p)) ::
            GebBoot.«Prelude.single» (sexpTree A))) [])
      (declare st p (qualify inst p) >>= fun st' ↦
        emitForm lrec st' (paramForm (qualify inst p) A) []) := by
  rw [qualify_eq, paramForm_eq]
  have hd := declare_mirrors h p (qualify inst p)
  cases hl : declare st p (qualify inst p) with
  | error e =>
    rw [hl] at hd
    rw [emitRaw_fail _ hd]
    exact hd
  | ok st' =>
    rw [hl] at hd
    have hr := emitRaw_rel hd.2 _ (bare_paramForm (qualify inst p) A hA) []
    change Mirrors _ _ (emitForm lrec st' (paramForm (qualify inst p) A) [])
    rw [emitForm_bare lrec st' _ (bare_paramForm _ A hA)]
    exact ⟨hr.ok, hr⟩

/-- The type parameters bound at an instance written in Geb mirror Lean's, where the arguments
have no uses and are as many as the parameters. -/
theorem paramFold_mirrors {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} (lrec : ElabK) (inst : Ident) (params : List Ident)
    (args : List SExp) (hargs : ∀ a ∈ args, Bare a) (hl : params.length = args.length)
    {s : ModSt} {st : ElabState} (h : StRel RR MR s st) :
    Mirrors (StRel RR MR)
      (Const.foldr (fun p (k : Tree → ModSt → ModSt) i acc ↦ k (Const.add i (leaf 1))
          (GebBoot.«Modules.emitRaw» (GebBoot.«Modules.declare» acc p
              (GebBoot.«Modules.qualify» (nameTree inst) p))
            (GebBoot.«Modules.mkList» (GebBoot.«Modules.aDeftypeM» ::
              GebBoot.«Modules.atomOf» (GebBoot.«Modules.qualify» (nameTree inst) p) ::
                GebBoot.«Prelude.single» (GebBoot.«Prelude.at» (args.map sexpTree) i))) []))
        (fun _ acc ↦ acc) (params.map nameTree) (leaf 0) s)
      ((params.zip args).foldlM (fun acc q ↦ declare acc q.1 (qualify inst q.1) >>= fun st' ↦
        emitForm lrec st' (paramForm (qualify inst q.1) q.2) []) st) := by
  rw [foldr_zip (fun acc p a ↦ GebBoot.«Modules.emitRaw» (GebBoot.«Modules.declare» acc p
      (GebBoot.«Modules.qualify» (nameTree inst) p))
    (GebBoot.«Modules.mkList» (GebBoot.«Modules.aDeftypeM» ::
      GebBoot.«Modules.atomOf» (GebBoot.«Modules.qualify» (nameTree inst) p) ::
        GebBoot.«Prelude.single» a)) []) (args.map sexpTree) (params.map nameTree) 0 s
      (by rw [List.length_map, List.length_map, hl, Nat.add_zero]),
    List.drop_zero, List.zip_map, List.foldl_map]
  have := mirrors_foldl (StRel RR MR) (fun q : Ident × SExp ↦ (nameTree q.1, sexpTree q.2))
    (fun acc (q : Tree × Tree) ↦ GebBoot.«Modules.emitRaw» (GebBoot.«Modules.declare» acc q.1
      (GebBoot.«Modules.qualify» (nameTree inst) q.1))
      (GebBoot.«Modules.mkList» (GebBoot.«Modules.aDeftypeM» ::
        GebBoot.«Modules.atomOf» (GebBoot.«Modules.qualify» (nameTree inst) q.1) ::
          GebBoot.«Prelude.single» q.2)) [])
    (fun acc q ↦ declare acc q.1 (qualify inst q.1) >>= fun st' ↦
      emitForm lrec st' (paramForm (qualify inst q.1) q.2) []) (params.zip args)
    (fun _ _ h ↦ h.ok) (fun q hq s st h ↦ paramStep_mirrors lrec h inst q.1 q.2
      (hargs q.2 (List.of_mem_zip hq).2))
    (fun s b hs ↦ by rw [declare_fail s _ _ hs, emitRaw_fail s hs]) s st h
  rw [List.foldl_map] at this
  exact this

theorem abbrsAfter_paramForm (A : Abbrs) (fl : Ident) (e : SExp) :
    abbrsAfter A (paramForm fl e) = A ++ [(fl, expandAbbrs A e)] := rfl

/-- The type parameters bound at an instance in Lean keep the names declared with type
parameters and their declarations, and type abbreviations without uses. -/
theorem paramFold_inv (lrec : ElabK) (inst : Ident) (qs : List (Ident × SExp))
    (hq : ∀ q ∈ qs, Bare q.2) : ∀ st st' : ElabState, (∀ q ∈ st.abbrs, Bare q.2) →
    qs.foldlM (fun acc q ↦ declare acc q.1 (qualify inst q.1) >>= fun st' ↦
      emitForm lrec st' (paramForm (qualify inst q.1) q.2) []) st = .ok st' →
    st'.polys = st.polys ∧ st'.decls = st.decls ∧ ∀ q ∈ st'.abbrs, Bare q.2 := by
  refine List.rec (fun _ st st' hA h ↦ ?_) (fun q qs ih hq st st' hA h ↦ ?_) qs hq
  · cases h
    exact ⟨rfl, rfl, hA⟩
  · rw [List.foldlM_cons, declare_lean] at h
    by_cases hc : ((st.vis.lookup q.1).isSome ||
        (reservedNames ++ moduleKeywords).contains q.1) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
      cases h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
      have hb := hq q List.mem_cons_self
      rw [pure_bind, emitForm_bare lrec _ _ (bare_paramForm (qualify inst q.1) _ hb)] at h
      have hA' : ∀ r ∈ (emitted { st with vis := st.vis ++ [(q.1, qualify inst q.1)] }
          (paramForm (qualify inst q.1) q.2) []).abbrs, Bare r.2 := by
        intro r hr
        rw [emitted, abbrsAfter_paramForm] at hr
        rcases List.mem_append.mp hr with hr | hr
        · exact hA r hr
        · rw [List.mem_singleton] at hr
          rw [hr]
          exact bare_expandAbbrs hA _ hb
      exact ih (fun q hq' ↦ hq q (List.mem_cons_of_mem _ hq'))
        (emitted { st with vis := st.vis ++ [(q.1, qualify inst q.1)] }
          (paramForm (qualify inst q.1) q.2) []) st' hA' h

theorem emitForm_fail (grec : Tree → ModSt → Tree → ModSt) (s : ModSt) (h : s.1 = leaf 0)
    (e : Tree) (mem : List Tree) : GebBoot.«Modules.emitForm» grec s e mem = s := by
  unfold GebBoot.«Modules.emitForm»
  rw [h, ite_eq_right_of_eq_false (Const.arity (GebBoot.«Modules.stPolys» s)) (leaf 0)
    (eq_false (by rw [label_leaf]; exact fun h ↦ h rfl)), label_leaf,
    ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h rfl)]
  exact emitRaw_fail s h e mem

theorem emitDecl_fail (grec : Tree → ModSt → Tree → ModSt) (s : ModSt) (h : s.1 = leaf 0)
    (vis kw fl : Tree) (ctor : Tree → Tree) (rest : List Tree) :
    (GebBoot.«Modules.emitDecl» grec s vis kw fl ctor rest).1 = leaf 0 := by
  unfold GebBoot.«Modules.emitDecl»
  dsimp only
  repeat' split
  all_goals first | rfl | (rw [emitForm_fail grec s h]; exact h)

/-- A step written in Geb after a state mirrors Lean's step after its value, where a failed state
fails the step. -/
theorem mirrors_bind {α β : Type} {R : ModSt → α → Prop} {R' : ModSt → β → Prop} {s : ModSt}
    {x : Elab α} (F : ModSt → ModSt) {f : α → Elab β} (hx : Mirrors R s x)
    (hf : ∀ s' a, x = .ok a → s'.1 = leaf 1 → R s' a → Mirrors R' (F s') (f a))
    (hfail : ∀ s', s'.1 = leaf 0 → (F s').1 = leaf 0) : Mirrors R' (F s) (x >>= f) := by
  cases x with
  | error e => exact hfail s hx
  | ok a => exact hf s a rfl hx.1 hx.2

/-- The state an instance's parameters are bound from, written in Geb, holds Lean's. -/
theorem instStart_rel {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {s : ModSt} {st : ElabState} (h : StRel RR MR s st)
    {sc : Tree} {V : Visible} (hV : VisRel sc V) (inst : Ident) :
    StRel RR MR (GebBoot.«Modules.mkSt» sc (GebBoot.«Modules.stOut» s)
      (GebBoot.«Modules.stReg» s) [] [] (GebBoot.«Modules.stMods» s)
      (GebBoot.«Modules.pxMk» (GebBoot.«Modules.pxPolys» (GebBoot.«Modules.stPx» s))
        (GebBoot.«Trie.put» (nameTree inst) (leaf 0)
          (GebBoot.«Modules.pxInsts» (GebBoot.«Modules.stPx» s)))
        (GebBoot.«Modules.pxAbbrs» (GebBoot.«Modules.stPx» s))
        (GebBoot.«Modules.pxGeneric» (GebBoot.«Modules.stPx» s))
        (GebBoot.«Modules.pxFound» (GebBoot.«Modules.stPx» s))))
      { st with vis := V, exports := [], members := [], insts := st.insts ++ [inst] } := by
  refine ⟨rfl, hV, h.out, h.reg, rfl, rfl, h.mods, ?_, ?_, ?_, ?_, ?_, ?_, h.px.bare⟩
  · change PolyRel (Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 0)) _
    rw [child_pxMk]
    exact h.px.polys
  · change DeclRel (Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 0)) _
    rw [child_pxMk]
    exact h.px.decls
  · intro i
    change GebBoot.«Prelude.isSome» (GebBoot.«Trie.find» (nameTree i)
      (Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 1))) = _
    rw [child_pxMk, List.getD_cons_succ, List.getD_cons_zero, find_put, List.contains_append,
      List.contains_cons, List.contains_nil, beq_chars]
    by_cases hi : i = inst
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (congrArg nameTree hi)), decide_eq_true hi]
      cases st.insts.contains i <;> rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun e ↦ hi (nameTree_injective e)),
        decide_eq_false hi, Bool.or_false, Bool.or_false]
      exact h.px.insts i
  · change AbbrRel (Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 2)) _
    rw [child_pxMk]
    exact h.px.abbrs
  · change Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 3) = _
    rw [child_pxMk]
    exact h.px.generic
  · change Const.child (GebBoot.«Modules.pxMk» _ _ _ _ _) (leaf 4) = _
    rw [child_pxMk]
    exact h.px.found

/-- The declarations with type parameters hold forms as the reader writes them. -/
def DeclsPlain (st : ElabState) : Prop :=
  ∀ q d, st.decls.lookup q = some d → Plain d.kw ∧ ∀ c ∈ d.rest, Plain c

/-- The instance of a declaration with type parameters written in Geb mirrors
{name}`Geb.Kernel.instanceOf`, at arguments without uses, as many as the declaration's
parameters. -/
theorem instanceOf_mirrors {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {grec : Tree → ModSt → Tree → ModSt} {lrec : ElabK}
    {s : ModSt} {st : ElabState} (hc : EmitCtx RR MR grec lrec s st) (hpl : DeclsPlain st)
    (p : Ident) (args : List SExp) (hargs : ∀ a ∈ args, Bare a)
    (hlen : ∀ d, st.decls.lookup p = some d → d.params.length = args.length) :
    Mirrors (UseRel RR MR st)
      (GebBoot.«Modules.instanceOf» grec s (useTree (RoseTree.node (some p) args)))
      (instanceOf lrec st p args) := by
  unfold GebBoot.«Modules.instanceOf» instanceOf
  rw [useTree_node, Option.getD_some]
  dsimp only
  simp only [child_eq, RoseTree.children_node, children_mk, label_leaf, List.getD_cons_zero,
    drop_eq, List.drop_one, List.tail_cons, instName_eq]
  have hD : DeclRel (GebBoot.«Modules.stPolys» s) st.decls := hc.rel.px.decls
  cases hd : st.decls.lookup p with
  | none =>
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hD.none p hd]; exact fun h ↦ h rfl))]
    rfl
  | some d =>
    obtain ⟨hs, he⟩ := hD.some p d hd
    rw [hs, label_leaf, ite_eq_left_of_eq_true _ _ (eq_true Nat.one_ne_zero)]
    generalize GebBoot.«Prelude.get» (GebBoot.«Modules.polyAt» (GebBoot.«Modules.stPolys» s)
      (nameTree p)) = dd at he ⊢
    have h2 := he.params
    have h3 := he.kw
    have h4 := he.rest
    have h5 := he.scope
    have h6 := he.pre
    simp only [child_eq, label_leaf] at h2 h3 h4 h5 h6
    rw [he.label, show Const.eq (leaf 1) (leaf 1) = leaf 1 from rfl, label_leaf,
      ite_eq_left_of_eq_true _ _ (eq_true Nat.one_ne_zero), h2, h3, h4, h6]
    generalize (RoseTree.children dd).getD 5 (leaf 0) = sc at h5 ⊢
    obtain ⟨hkw, hrest⟩ := hpl p d hd
    have hctor : ∀ c, GebBoot.«Modules.instName» (GebBoot.«Modules.qualify» (nameTree d.pre)
        (nameTree c)) (args.map sexpTree) = nameTree (instName (qualify d.pre c) args) :=
      fun c ↦ by rw [qualify_eq, instName_eq]
    rw [show ∀ m, need (some d) m = pure d from fun _ ↦ rfl, pure_bind]
    refine mirrors_bind (fun s1 ↦
      if (GebBoot.«Modules.emitDecl» grec s1 (GebBoot.«Modules.stVis» s1) (sexpTree d.kw)
          (nameTree (instName p args))
          (fun c ↦ GebBoot.«Modules.instName» (GebBoot.«Modules.qualify» (nameTree d.pre) c)
            (args.map sexpTree)) (d.rest.map sexpTree)).1.label ≠ 0 then
        GebBoot.«Modules.mkSt» (GebBoot.«Modules.stVis» s)
          (GebBoot.«Modules.stOut» (GebBoot.«Modules.emitDecl» grec s1
            (GebBoot.«Modules.stVis» s1) (sexpTree d.kw) (nameTree (instName p args))
            (fun c ↦ GebBoot.«Modules.instName» (GebBoot.«Modules.qualify» (nameTree d.pre) c)
              (args.map sexpTree)) (d.rest.map sexpTree)))
          (GebBoot.«Modules.stReg» (GebBoot.«Modules.emitDecl» grec s1
            (GebBoot.«Modules.stVis» s1) (sexpTree d.kw) (nameTree (instName p args))
            (fun c ↦ GebBoot.«Modules.instName» (GebBoot.«Modules.qualify» (nameTree d.pre) c)
              (args.map sexpTree)) (d.rest.map sexpTree)))
          (GebBoot.«Modules.stEx» s) (GebBoot.«Modules.stMem» s)
          (GebBoot.«Modules.stMods» (GebBoot.«Modules.emitDecl» grec s1
            (GebBoot.«Modules.stVis» s1) (sexpTree d.kw) (nameTree (instName p args))
            (fun c ↦ GebBoot.«Modules.instName» (GebBoot.«Modules.qualify» (nameTree d.pre) c)
              (args.map sexpTree)) (d.rest.map sexpTree)))
          (GebBoot.«Modules.stPx» (GebBoot.«Modules.emitDecl» grec s1
            (GebBoot.«Modules.stVis» s1) (sexpTree d.kw) (nameTree (instName p args))
            (fun c ↦ GebBoot.«Modules.instName» (GebBoot.«Modules.qualify» (nameTree d.pre) c)
              (args.map sexpTree)) (d.rest.map sexpTree)))
      else GebBoot.«Modules.stFail»)
      (paramFold_mirrors lrec (instName p args) d.params args hargs (hlen d hd)
        (instStart_rel hc.rel h5 (instName p args))) ?_ ?_
    · intro s1 st1 hx _ h1
      obtain ⟨hp1, hd1, ha1⟩ := paramFold_inv lrec (instName p args) (d.params.zip args)
        (fun q hq ↦ hargs q.2 (List.of_mem_zip hq).2)
        (ElabState.mk d.scope st.out st.reg [] [] st.mods st.polys st.decls
          (st.insts ++ [instName p args]) st.abbrs st.generic st.users st.instances)
        st1 hc.abbrs hx
      have hU : UseRel RR MR st1 = UseRel RR MR st := by
        funext s' st'
        unfold UseRel
        rw [hp1, hd1]
      have hctx : EmitCtx RR MR grec lrec s1 st1 :=
        ⟨h1, fun s' st' q as hu hb hl ↦ hU ▸ hc.uses s' st' q as (hU ▸ hu) hb (hd1 ▸ hl),
          ha1, fun q hq ↦ by
          rw [hp1] at hq
          obtain ⟨d', hd', hq'⟩ := hc.declared q hq
          exact ⟨d', by rw [hd1]; exact hd', by rw [hp1]; exact hq'⟩⟩
      have hE := emitDecl_mirrors hctx h1.vis d.kw hkw (instName p args)
        (fun c ↦ GebBoot.«Modules.instName» (GebBoot.«Modules.qualify» (nameTree d.pre) c)
          (args.map sexpTree))
        (fun c ↦ instName (qualify d.pre c) args) hctor d.rest hrest
      rw [hU] at hE
      refine mirrors_bind (fun s2 ↦ if s2.1.label ≠ 0 then
          GebBoot.«Modules.mkSt» (GebBoot.«Modules.stVis» s) (GebBoot.«Modules.stOut» s2)
            (GebBoot.«Modules.stReg» s2) (GebBoot.«Modules.stEx» s) (GebBoot.«Modules.stMem» s)
            (GebBoot.«Modules.stMods» s2) (GebBoot.«Modules.stPx» s2)
        else GebBoot.«Modules.stFail») hE ?_ ?_
      · intro s2 st2 _ hok2 ⟨h2, hp2, hd2⟩
        rw [hok2, label_leaf, ite_eq_left_of_eq_true _ _ (eq_true Nat.one_ne_zero)]
        exact ⟨rfl, ⟨rfl, hc.rel.vis, h2.out, h2.reg, hc.rel.ex, hc.rel.mem, h2.mods,
          ⟨h2.px.polys, h2.px.decls, h2.px.insts, h2.px.abbrs, h2.px.generic, h2.px.found,
            h2.px.bare⟩⟩, hp2, hd2⟩
      · intro s2 hs2
        rw [hs2, label_leaf, ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h rfl)]
        rfl
    · intro s1 hs1
      rw [emitDecl_fail grec s1 hs1, label_leaf,
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h rfl)]
      rfl

/-! ## Declarations -/

/-- The elaboration of a declaration with type parameters written in Geb, once its names are
declared: its entry and its constructors' recorded, and its instance at opaque arguments
elaborated. -/
def gebPolyDecl (grec : Tree → ModSt → Tree → ModSt) (pre : Tree) (s2 : ModSt) (kw fl : Tree)
    (params rest ctors : List Tree) (scope : Tree) : ModSt :=
  let px := GebBoot.«Modules.stPx» s2
  let np := GebBoot.«Prelude.length» params
  let sorts := GebBoot.«Modules.sortArgs» params
  let sortForms := Const.foldr (fun a acc ↦
    GebBoot.«Modules.mkList» (GebBoot.«Modules.aSort» :: GebBoot.«Prelude.single» a) :: acc)
    [] sorts
  let polys := GebBoot.«Trie.put» fl (Const.node (leaf 1) (np :: fl ::
      Const.node (leaf 0) (GebBoot.«Modules.atomNames» params) :: kw :: Const.node (leaf 0) rest ::
        scope :: GebBoot.«Prelude.single» pre))
    (Const.foldr (fun c t ↦ GebBoot.«Trie.put» (GebBoot.«Modules.qualify» pre
        (GebBoot.«Reader.nameOf» (Const.child c (leaf 0)))) (GebBoot.«Reader.node2» (leaf 0) np fl)
        t)
      (GebBoot.«Modules.pxPolys» px) ctors)
  let use := Const.node (leaf 3) (fl :: sorts)
  let s3 := GebBoot.«Modules.mkSt» (GebBoot.«Modules.stVis» s2) (GebBoot.«Modules.stOut» s2)
    (GebBoot.«Modules.stReg» s2) (GebBoot.«Modules.stEx» s2) (GebBoot.«Modules.stMem» s2)
    (GebBoot.«Modules.stMods» s2) (GebBoot.«Modules.pxMk» polys (GebBoot.«Modules.pxInsts» px)
      (GebBoot.«Modules.pxAbbrs» px) (GebBoot.«Modules.pxGeneric» px)
      (GebBoot.«Modules.pxFound» px))
  if (GebBoot.«Modules.pxGeneric» px).label ≠ 0 then
    grec (Const.node (leaf 0) []) (GebBoot.«Modules.withOut» s3
      (GebBoot.«Prelude.append» (GebBoot.«Prelude.reverse» sortForms) (GebBoot.«Modules.stOut» s3)))
      use
  else
    let g := grec (Const.node (leaf 0) []) (GebBoot.«Modules.mkSt» (GebBoot.«Modules.stVis» s3) []
      (GebBoot.«Modules.stReg» s3) (GebBoot.«Modules.stEx» s3) (GebBoot.«Modules.stMem» s3)
      (GebBoot.«Modules.stMods» s3) (GebBoot.«Modules.pxMk» polys (GebBoot.«Modules.pxInsts» px)
        (GebBoot.«Modules.pxAbbrs» px) (leaf 1) (GebBoot.«Modules.pxFound» px))) use
    if g.1.label ≠ 0 then
      GebBoot.«Modules.withOut» s3 (GebBoot.«Modules.mkList» (GebBoot.«Modules.aGeneric» ::
        GebBoot.«Prelude.append» sortForms (GebBoot.«Prelude.reverse» (GebBoot.«Modules.stOut» g)))
          :: GebBoot.«Modules.stOut» s3)
    else GebBoot.«Modules.stFail»

/-- Whether a declaration's forms after its name are as many as its keyword takes, written in
Geb. -/
def gebForms (kw : Tree) (k : Tree) (rest : List Tree) : Tree :=
  if (GebBoot.«Prelude.or» (GebBoot.«Reader.named» kw GebBoot.«Reader.kwDef»)
      (GebBoot.«Prelude.or» (GebBoot.«Reader.named» kw GebBoot.«Reader.kwDeftype»)
        (GebBoot.«Reader.named» kw GebBoot.«Reader.kwDefnum»))).label ≠ 0 then
    Const.eq k (leaf 3)
  else if (GebBoot.«Reader.named» kw GebBoot.«Datatype.kwDefn»).label ≠ 0 then Const.eq k (leaf 5)
  else if (GebBoot.«Reader.named» kw GebBoot.«Datatype.kwData»).label ≠ 0 then
    GebBoot.«Modules.ctorsOk» rest
  else leaf 0

/-- Whether a declaration's type parameters are names of a definition, a function or a
datatype, written in Geb. -/
def gebTyped (kw : Tree) (poly : Tree) (params : List Tree) : Tree :=
  if poly.label ≠ 0 then
    GebBoot.«Prelude.and» (GebBoot.«Prelude.or» (GebBoot.«Reader.named» kw GebBoot.«Reader.kwDef»)
      (GebBoot.«Prelude.or» (GebBoot.«Reader.named» kw GebBoot.«Datatype.kwDefn»)
        (GebBoot.«Reader.named» kw GebBoot.«Datatype.kwData»)))
      (GebBoot.«Prelude.and» (GebBoot.«Reader.nonEmpty» params)
        (Const.foldr (fun p r ↦ GebBoot.«Prelude.and» (GebBoot.«Reader.isAtom» p) r) (leaf 1)
          params))
  else leaf 1

/-- The elaboration of one declaration written in Geb, its declaration with type parameters
after its names are declared, where no constructor takes the name of another declaration with
type parameters, by {lit}`gebPolyDecl`. -/
def gebElabDecl (grec : Tree → ModSt → Tree → ModSt) (pre : Tree) (s : ModSt) (e : Tree) :
    ModSt :=
  let es := Const.children e
  let k := Const.arity e
  let kw := GebBoot.«Prelude.at» es (leaf 0)
  let x := GebBoot.«Prelude.at» es (leaf 1)
  let rest := GebBoot.«Prelude.drop» (leaf 2) es
  let isData := GebBoot.«Reader.named» kw GebBoot.«Datatype.kwData»
  let poly := if (GebBoot.«Reader.isList» x).label ≠ 0 then
    GebBoot.«Reader.nonEmpty» (Const.children x) else leaf 0
  let h := if poly.label ≠ 0 then Const.child x (leaf 0) else x
  let params := if poly.label ≠ 0 then GebBoot.«Prelude.drop» (leaf 1) (Const.children x) else []
  if (if s.1.label ≠ 0 then if (Const.lt (leaf 1) k).label ≠ 0 then
      if (GebBoot.«Reader.isAtom» h).label ≠ 0 then
        GebBoot.«Prelude.and» (gebForms kw k rest) (gebTyped kw poly params)
      else leaf 0 else leaf 0 else leaf 0).label ≠ 0 then
    let n := GebBoot.«Reader.nameOf» h
    let fl := GebBoot.«Modules.qualify» pre n
    let s1 := GebBoot.«Modules.declare» s n fl
    let ctors := if isData.label ≠ 0 then rest else []
    let s2 := GebBoot.«Modules.declareAll» s1 (Const.foldr (fun c acc ↦
      GebBoot.«Reader.node2» (leaf 0) (GebBoot.«Reader.nameOf» (Const.child c (leaf 0)))
        (GebBoot.«Modules.qualify» pre (GebBoot.«Reader.nameOf» (Const.child c (leaf 0)))) :: acc)
      [] ctors)
    let scope := if isData.label ≠ 0 then GebBoot.«Modules.stVis» s1 else GebBoot.«Modules.stVis» s
    if (if s2.1.label ≠ 0 then leaf 0 else leaf 1).label ≠ 0 then GebBoot.«Modules.stFail»
    else if (if poly.label ≠ 0 then GebBoot.«Modules.ctorClash» (GebBoot.«Modules.stPolys» s2)
        pre fl ctors else leaf 0).label ≠ 0 then GebBoot.«Modules.stFail»
    else if poly.label ≠ 0 then gebPolyDecl grec pre s2 kw fl params rest ctors scope
    else GebBoot.«Modules.emitDecl» grec s2 scope kw fl (fun c ↦ GebBoot.«Modules.qualify» pre c)
      rest
  else GebBoot.«Modules.stFail»

theorem elabDecl_geb (grec : Tree → ModSt → Tree → ModSt) (pre : Tree) (s : ModSt) (e : Tree) :
    GebBoot.«Modules.elabDecl» grec pre s e = gebElabDecl grec pre s e := rfl

theorem useRel_congr {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {st st' : ElabState} (hp : st'.polys = st.polys)
    (hd : st'.decls = st.decls) : UseRel RR MR st' = UseRel RR MR st := by
  funext s' st''
  unfold UseRel
  rw [hp, hd]

/-- The invariants of emission hold of a state with the names declared with type parameters,
their declarations and the type abbreviations of another's. -/
theorem EmitCtx.transfer {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {grec : Tree → ModSt → Tree → ModSt} {lrec : ElabK}
    {s s' : ModSt} {st st' : ElabState} (hc : EmitCtx RR MR grec lrec s st)
    (h : StRel RR MR s' st') (hp : st'.polys = st.polys) (hd : st'.decls = st.decls)
    (ha : st'.abbrs = st.abbrs) : EmitCtx RR MR grec lrec s' st' :=
  ⟨h, fun s'' st'' q as hu hb hl ↦ (useRel_congr hp hd) ▸
      hc.uses s'' st'' q as ((useRel_congr hp hd) ▸ hu) hb (hd ▸ hl), ha ▸ hc.abbrs,
    fun q hq ↦ by
      rw [hp] at hq
      obtain ⟨d', hd', hq'⟩ := hc.declared q hq
      exact ⟨d', by rw [hd]; exact hd', by rw [hp]; exact hq'⟩⟩

/-- The number of a declaration's forms after its name that its keyword takes, as
{name}`Geb.Kernel.elabDecl` reads it. -/
def formsOf (kw : SExp) (rest : List SExp) : Option ℕ :=
  if isKw kw "def" || isKw kw "deftype" || isKw kw "defnum" then some 1
  else if isKw kw "defn" then some 3 else if isKw kw "data" then some rest.length else none

/-- The elaboration of a declaration whose name is a name, without type parameters. -/
theorem elabDecl_atom (rec : ElabK) (pre : Ident) (st : ElabState) (kw : SExp) (n : Ident)
    (rest : List SExp) :
    elabDecl rec pre st (slist (kw :: atom n :: rest)) = (do
      unless formsOf kw rest == some rest.length do throw otherForm
      let st1 ← declare st n (qualify pre n)
      let ctors ← if isKw kw "data" then ctorsOf rest else pure []
      let st2 ← declareAll st1 (ctors.map fun (c, _) ↦ (c, qualify pre c))
      emitDecl rec st2 (if isKw kw "data" then st1.vis else st.vis) kw (qualify pre n)
        (qualify pre) rest) := by
  unfold elabDecl formsOf slist atom
  simp only [RoseTree.children_node, RoseTree.label_node]
  rfl

/-- The elaboration of a declaration without type parameters written in Geb, once its forms are
as many as its keyword takes: its name and its constructors' declared, and its forms emitted. -/
def gebDeclBody (grec : Tree → ModSt → Tree → ModSt) (pre : Ident) (s : ModSt) (kw : SExp)
    (n : Ident) (rest : List SExp) (isData : Bool) : ModSt :=
  let s1 := GebBoot.«Modules.declare» s (nameTree n)
    (GebBoot.«Modules.qualify» (nameTree pre) (nameTree n))
  let s2 := GebBoot.«Modules.declareAll» s1 (Const.foldr (fun c acc ↦
    GebBoot.«Reader.node2» (leaf 0) (GebBoot.«Reader.nameOf» (Const.child c (leaf 0)))
      (GebBoot.«Modules.qualify» (nameTree pre) (GebBoot.«Reader.nameOf» (Const.child c (leaf 0))))
        :: acc) [] (if isData then rest.map sexpTree else []))
  if s2.1.label = 0 then GebBoot.«Modules.stFail»
  else GebBoot.«Modules.emitDecl» grec s2
    (if isData then GebBoot.«Modules.stVis» s1 else GebBoot.«Modules.stVis» s) (sexpTree kw)
    (GebBoot.«Modules.qualify» (nameTree pre) (nameTree n))
    (fun c ↦ GebBoot.«Modules.qualify» (nameTree pre) c) (rest.map sexpTree)

/-- The elaboration of a declaration whose name is a name, without type parameters, written in
Geb: a failure unless its forms are as many as its keyword takes, and otherwise
{name}`gebDeclBody`. -/
theorem gebElabDecl_atom (grec : Tree → ModSt → Tree → ModSt) (pre : Ident) (s : ModSt)
    (hs : s.1 = leaf 1) (kw : SExp) (n : Ident) (rest : List SExp) :
    gebElabDecl grec (nameTree pre) s (sexpTree (slist (kw :: atom n :: rest))) =
      if (gebForms (sexpTree kw) (leaf (rest.length + 2)) (rest.map sexpTree)).label = 0 then
        GebBoot.«Modules.stFail»
      else gebDeclBody grec pre s kw n rest (isKw kw "data") := by
  unfold gebElabDecl gebDeclBody
  simp only [children_slist, arity_slist, List.map_cons, at_eq, List.getD_cons_zero,
    List.getD_cons_succ, drop_eq, List.drop_succ_cons, List.drop_zero, isList_sexpTree,
    label_atom, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
    isAtom_sexpTree, nameOf_atom, hs, label_leaf, Option.isSome_some,
    FreeTopos.Agreement.Base.lt_leaf, List.length_cons, ne_eq, not_true_eq_false,
    Nat.succ_ne_zero, not_false_eq_true, ofBool, gebTyped, kwData_eq, named_eq,
    decide_eq_true (show 1 < rest.length + 1 + 1 by omega), GebBoot.«Prelude.and»]
  cases isKw kw "data" <;>
    by_cases hg :
      (gebForms (sexpTree kw) (leaf (rest.length + 2)) (rest.map sexpTree)).label = 0 <;>
    simp only [hg, label_leaf, ↓reduceIte, Bool.false_eq_true, not_true_eq_false,
      not_false_eq_true, one_ne_zero] <;>
    split_ifs <;> simp_all

/-- A failed state is kept by the declaration of names written in Geb. -/
theorem declareAll_fail (s : ModSt) (h : s.1 = leaf 0) (xs : List Tree) :
    GebBoot.«Modules.declareAll» s xs = s := by
  change Const.foldr (fun e (k : ModSt → ModSt) s ↦
    k (GebBoot.«Modules.declare» s (Const.child e (leaf 0)) (Const.child e (leaf 1))))
    (fun s ↦ s) xs s = s
  rw [Const.foldr]
  refine List.rec (fun s _ ↦ rfl) (fun e xs ih s h ↦ ?_) xs s h
  rw [List.foldr_cons, declare_fail s _ _ h]
  exact ih s h

/-- The declaration of a name keeps the names declared with type parameters, their declarations
and the type abbreviations. -/
theorem declare_keeps {st st' : ElabState} {x fl : Ident} (h : declare st x fl = .ok st') :
    st'.polys = st.polys ∧ st'.decls = st.decls ∧ st'.abbrs = st.abbrs := by
  unfold declare at h
  split at h
  · cases h
  · cases h
    exact ⟨rfl, rfl, rfl⟩

/-- The declaration of names keeps the names declared with type parameters, their declarations
and the type abbreviations. -/
theorem declareAll_keeps (es : Visible) : ∀ {st st' : ElabState}, declareAll st es = .ok st' →
    st'.polys = st.polys ∧ st'.decls = st.decls ∧ st'.abbrs = st.abbrs := by
  refine List.rec (motive := fun es ↦ ∀ {st st' : ElabState}, declareAll st es = .ok st' →
    st'.polys = st.polys ∧ st'.decls = st.decls ∧ st'.abbrs = st.abbrs)
    (fun h ↦ ?_) (fun e es ih st st' h ↦ ?_) es
  · cases h
    exact ⟨rfl, rfl, rfl⟩
  · unfold declareAll at h
    rw [List.foldlM_cons] at h
    obtain ⟨x, fl⟩ := e
    dsimp only at h
    cases hd : declare st x fl with
    | error _ => rw [hd] at h; cases h
    | ok st1 =>
      rw [hd] at h
      obtain ⟨hp, hd', ha⟩ := ih h
      obtain ⟨hp1, hd1, ha1⟩ := declare_keeps hd
      exact ⟨hp.trans hp1, hd'.trans hd1, ha.trans ha1⟩

/-- The constructor names of a datatype's forms, with their qualified names, written in Geb. -/
theorem ctorPairs_eq (pre : Ident) (cs : List (Ident × List SExp)) :
    Const.foldr (fun c acc ↦
      GebBoot.«Reader.node2» (leaf 0) (GebBoot.«Reader.nameOf» (Const.child c (leaf 0)))
        (GebBoot.«Modules.qualify» (nameTree pre)
          (GebBoot.«Reader.nameOf» (Const.child c (leaf 0)))) :: acc) []
      ((cs.map ctorSExp).map sexpTree) =
      (cs.map fun (c, _) ↦ (c, qualify pre c)).map pairTree := by
  rw [Const.foldr]
  refine List.rec rfl (fun p cs ih ↦ ?_) cs
  rw [List.map_cons, List.map_cons, List.foldr_cons, ih, List.map_cons, List.map_cons, ctorSExp,
    sexpTree_slist, child_eq, RoseTree.children_node, label_leaf, List.map_cons,
    List.getD_cons_zero, nameOf_atom, qualify_eq]
  rfl

/-- The keyword {lit}`data` is none of the other keywords of a declaration. -/
theorem isKw_data {kw : SExp} (h : isKw kw "data" = true) :
    (isKw kw "def" || isKw kw "deftype" || isKw kw "defnum") = false ∧
      isKw kw "defn" = false := by
  obtain ⟨a, cs, rfl⟩ : ∃ a cs, kw = RoseTree.node a cs :=
    ⟨kw.label, kw.children, (RoseTree.node_label_children kw).symm⟩
  rw [isKw_node] at h ⊢
  rw [isKw_node, isKw_node, isKw_node]
  cases a with
  | none => cases h
  | some x =>
    obtain rfl : x = "data".toList := of_decide_eq_true h
    exact ⟨rfl, rfl⟩

/-- The body of the elaboration of a declaration without type parameters written in Geb mirrors
Lean's, where the constructors of a datatype are read. -/
theorem declBody_mirrors {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {grec : Tree → ModSt → Tree → ModSt} {lrec : ElabK}
    {s : ModSt} {st : ElabState} (hc : EmitCtx RR MR grec lrec s st) (pre : Ident) (kw : SExp)
    (hkw : Plain kw) (n : Ident) (rest : List SExp) (hrest : ∀ c ∈ rest, Plain c)
    (isData : Bool)
    (hdata : isData = true → ∃ cs, ctorsOf rest = .ok cs ∧ rest = cs.map ctorSExp) :
    Mirrors (UseRel RR MR st) (gebDeclBody grec pre s kw n rest isData) (do
      let st1 ← declare st n (qualify pre n)
      let ctors ← if isData then ctorsOf rest else pure []
      let st2 ← declareAll st1 (ctors.map fun (c, _) ↦ (c, qualify pre c))
      emitDecl lrec st2 (if isData then st1.vis else st.vis) kw (qualify pre n)
        (qualify pre) rest) := by
  unfold gebDeclBody
  dsimp only
  rw [qualify_eq]
  have h1 := declare_mirrors hc.rel n (qualify pre n)
  generalize GebBoot.«Modules.declare» s (nameTree n) (nameTree (qualify pre n)) = s1 at h1 ⊢
  cases hd : declare st n (qualify pre n) with
  | error e =>
    rw [hd] at h1
    rw [declareAll_fail s1 h1, h1]
    exact rfl
  | ok st1 =>
    rw [hd] at h1
    obtain ⟨h1ok, h1r⟩ := h1
    obtain ⟨hp1, hd1, ha1⟩ := declare_keeps hd
    cases isData
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show GebBoot.«Modules.declareAll» s1 (Const.foldr (fun c acc ↦
        GebBoot.«Reader.node2» (leaf 0) (GebBoot.«Reader.nameOf» (Const.child c (leaf 0)))
          (GebBoot.«Modules.qualify» (nameTree pre)
            (GebBoot.«Reader.nameOf» (Const.child c (leaf 0)))) :: acc) [] []) = s1 from rfl,
        h1ok, label_leaf]
      simp only [one_ne_zero, ↓reduceIte]
      rw [← useRel_congr hp1 hd1]
      exact emitDecl_mirrors (hc.transfer h1r hp1 hd1 ha1) hc.rel.vis kw hkw (qualify pre n) _
        (qualify pre) (qualify_eq pre) rest hrest
    · obtain ⟨cs, hcs, rfl⟩ := hdata rfl
      simp only [↓reduceIte]
      rw [ctorPairs_eq, hcs]
      change Mirrors _ _ (declareAll st1 (cs.map fun (c, _) ↦ (c, qualify pre c)) >>= fun st2 ↦
        emitDecl lrec st2 st1.vis kw (qualify pre n) (qualify pre) (cs.map ctorSExp))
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
        obtain ⟨hp2, hd2', ha2⟩ := declareAll_keeps _ hd2
        rw [h2ok, label_leaf]
        simp only [one_ne_zero, ↓reduceIte]
        rw [← useRel_congr (hp2.trans hp1) (hd2'.trans hd1)]
        exact emitDecl_mirrors
          (hc.transfer h2r (hp2.trans hp1) (hd2'.trans hd1) (ha2.trans ha1)) h1r.vis kw hkw
          (qualify pre n) _ (qualify pre) (qualify_eq pre) _ hrest

/-- The elaboration of a declaration whose name is a name, without type parameters, written in
Geb mirrors {name}`Geb.Kernel.elabDecl`. -/
theorem elabDeclAtom_mirrors {RR : Tree → List (Ident × ModDef) → Prop}
    {MR : List Tree → List ModNode → Prop} {grec : Tree → ModSt → Tree → ModSt} {lrec : ElabK}
    {s : ModSt} {st : ElabState} (hc : EmitCtx RR MR grec lrec s st) (pre : Ident) (kw : SExp)
    (hkw : Plain kw) (n : Ident) (rest : List SExp) (hrest : ∀ c ∈ rest, Plain c) :
    Mirrors (UseRel RR MR st)
      (GebBoot.«Modules.elabDecl» grec (nameTree pre) s (sexpTree (slist (kw :: atom n :: rest))))
      (elabDecl lrec pre st (slist (kw :: atom n :: rest))) := by
  rw [elabDecl_geb, gebElabDecl_atom grec pre s hc.rel.ok, elabDecl_atom]
  unfold gebForms formsOf
  simp only [kwDef_eq, kwDeftype_eq, kwDefnum_eq, kwDefn_eq, kwData_eq, named_eq, or_ofBool,
    ite_ofBool, eq_ofBool, ← Bool.or_assoc]
  have hfail : ∀ e : String,
      Mirrors (UseRel RR MR st) GebBoot.«Modules.stFail» (.error e : Elab ElabState) :=
    fun _ ↦ rfl
  cases hD : isKw kw "data"
  · have hbody := declBody_mirrors hc pre kw hkw n rest hrest false (fun h ↦ by cases h)
    cases hG : (isKw kw "def" || isKw kw "deftype" || isKw kw "defnum")
    · cases hN : isKw kw "defn"
      · exact hfail _
      · by_cases hL : rest.length = 3
        · simp only [hL, Bool.false_eq_true, ↓reduceIte]
          exact hbody
        · have e1 : (rest.length + 2 == 5) = false := beq_false_of_ne (by omega)
          have e2 : (some 3 == some rest.length) = false :=
            beq_false_of_ne fun h ↦ hL (Option.some_inj.mp h).symm
          simp only [e1, e2, Bool.false_eq_true, ↓reduceIte, ofBool, label_leaf]
          exact hfail _
    · by_cases hL : rest.length = 1
      · simp only [hL, Bool.false_eq_true, ↓reduceIte]
        exact hbody
      · have e1 : (rest.length + 2 == 3) = false := beq_false_of_ne (by omega)
        have e2 : (some 1 == some rest.length) = false :=
          beq_false_of_ne fun h ↦ hL (Option.some_inj.mp h).symm
        simp only [e1, e2, Bool.false_eq_true, ↓reduceIte, ofBool, label_leaf]
        exact hfail _
  · obtain ⟨hG, hN⟩ := isKw_data hD
    rw [hG, hN]
    rcases ctors_cases rest hrest with ⟨cs, hcs, hr, hk⟩ | ⟨⟨e, he⟩, hk⟩
    · simp only [hk, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, label_leaf, one_ne_zero]
      exact declBody_mirrors hc pre kw hkw n rest hrest true fun _ ↦ ⟨cs, hcs, hr⟩
    · simp only [hk, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, label_leaf, he]
      cases declare st n (qualify pre n) <;> exact hfail _

end GebTests.Prototypes.Kernel.DeclMirror

end
