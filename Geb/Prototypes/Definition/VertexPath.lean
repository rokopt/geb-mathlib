/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import Geb.Prototypes.Definition.Vertex
public import Geb.Prototypes.Kernel.Annotation
meta import GebMeta -- shake: keep

set_option doc.verso true

/-!
# Vertices as paths of child positions

The vertices of a term ({name}`Geb.Definition.Vertex`) are a dependent type: a vertex of an
operation is the root or a direction followed by a vertex of that child, so a route that leaves
the term is not a vertex. The kernel's annotations address a rose tree by a list of child
positions from the root, read by the partial selection {name}`Geb.Kernel.Identity.subtree?`,
which fails on a route that leaves the tree. This module relates the two through the encoding
{name}`Geb.Definition.encode`, which tabulates an operation's children in the enumeration of its
directions.

A vertex's path ({lit}`Vertex.path`) lists, from the root, the position of each direction in that
enumeration. Selection commutes with it: the subtree of the encoding at a vertex's path is the
encoding of the subterm at the vertex ({lit}`subtree?_encode_path`). Every path at which the
selection succeeds is the path of exactly one vertex ({lit}`Vertex.path_ofPath`,
{lit}`Vertex.path_injective`), so the vertices of a term are equivalent to the paths at which
the selection succeeds on its encoding ({lit}`Vertex.equivPath`). Translation of vertices
({name}`Geb.Definition.Vertex.append`) is concatenation of paths ({lit}`Vertex.path_append`), so
the equivalence carries the directed-container structure of the vertices
{citeKey}`AhmanChapmanUustalu2014` to the monoid of lists, which is the form in which a
Nock axis, a word over the left and right children of a cell, addresses a noun. Mathlib's
{name}`PFunctor.Approx.Path` and {name}`PFunctor.M.IsPath` present the same refinement of
untyped routes by a predicate for the M-type.

## Main definitions

* {lit}`Vertex.path` — the child positions of a vertex.
* {lit}`Vertex.ofPath` — the vertex of a path at which the selection succeeds.
* {lit}`Vertex.equivPath` — vertices as the paths at which the selection succeeds.

## Main statements

* {lit}`subtree?_encode_path` — selection at a vertex's path is the encoded subterm.
* {lit}`Vertex.path_append` — translation is concatenation.
* {lit}`Vertex.path_injective`, {lit}`Vertex.path_ofPath` — the paths of vertices are
  exactly the paths at which the selection succeeds.

## References

* {citeKey}`AhmanChapmanUustalu2014` — directed containers.

## Tags

vertex, path, directed container, annotation, encoding
-/

@[expose] public section

namespace Geb.Definition

open PFunctor Geb.Kernel.Identity

universe uA u

variable {P : PFunctor.{uA, u}} {Γ : Type u} [∀ a : P.A, FinEnum (P.B a)]

/-! ## Selection by paths -/

/-- Selection at a path from no tree selects nothing. -/
theorem foldl_subtree_none {α : Type} (p : List ℕ) :
    p.foldl (fun o i ↦ o.bind fun s : RoseTree α ↦ s.children[i]?) none = none :=
  List.rec rfl (fun _ _ ih ↦ ih) p

/-- Selection at a path that begins with a child position selects in that child. -/
theorem subtree?_cons {α : Type} (t : RoseTree α) (i : ℕ) (p : List ℕ) :
    subtree? t (i :: p) = t.children[i]?.bind fun s ↦ subtree? s p := by
  change p.foldl _ (t.children[i]?) = _
  cases t.children[i]? with
  | none => exact foldl_subtree_none p
  | some s => rfl

/-- Selection in an encoded operation at a position of its directions selects in the child at
that direction. -/
theorem subtree?_encode_cons (opCode : P.A → ℕ) (varCode : Γ → ℕ) (a : P.A)
    (ts : P.B a → P.FreeM Γ) (i : ℕ) (hi : i < FinEnum.card (P.B a)) (p : List ℕ) :
    subtree? (encode opCode varCode (.liftBind a ts)) (i :: p) =
      subtree? (encode opCode varCode (ts (FinEnum.equiv.symm ⟨i, hi⟩))) p := by
  rw [subtree?_cons, encode_liftBind, RoseTree.children_node, List.getElem?_ofFn]
  simp [hi]

/-- Selection in an encoded operation beyond its directions selects nothing. -/
theorem subtree?_encode_cons_of_le (opCode : P.A → ℕ) (varCode : Γ → ℕ) (a : P.A)
    (ts : P.B a → P.FreeM Γ) (i : ℕ) (hi : FinEnum.card (P.B a) ≤ i) (p : List ℕ) :
    subtree? (encode opCode varCode (.liftBind a ts)) (i :: p) = none := by
  rw [subtree?_cons, encode_liftBind, RoseTree.children_node, List.getElem?_ofFn]
  simp [Nat.not_lt.mpr hi]

/-! ## The path of a vertex -/

/-- The path of a vertex: the position of each of its directions in the enumeration of the
directions of its operation, from the root. -/
def Vertex.path {t : P.FreeM Γ} : Vertex t → List ℕ :=
  FreeM.rec (motive := fun t ↦ Vertex t → List ℕ) (fun _ _ ↦ [])
    (fun _ _ ps v ↦ Option.elim v [] fun q ↦ (FinEnum.equiv q.1 : Fin _).val :: ps q.1 q.2) t

/-- Selection at the path of a vertex of a term's encoding is the encoding of the subterm at
the vertex. -/
theorem subtree?_encode_path (opCode : P.A → ℕ) (varCode : Γ → ℕ) (t : P.FreeM Γ)
    (v : Vertex t) :
    subtree? (encode opCode varCode t) v.path = some (encode opCode varCode (subterm t v)) := by
  refine FreeM.rec (motive := fun t ↦ ∀ v : Vertex t,
    subtree? (encode opCode varCode t) v.path = some (encode opCode varCode (subterm t v)))
    (fun _ _ ↦ rfl) ?_ t v
  intro a ts ih v
  match v with
  | none => rfl
  | some ⟨b, w⟩ =>
    change subtree? _ ((FinEnum.equiv b : Fin _).val :: Vertex.path (t := ts b) w) = _
    rw [subtree?_encode_cons opCode varCode a ts _ (FinEnum.equiv b).isLt]
    rw [Fin.eta, Equiv.symm_apply_apply]
    exact ih b w

/-- The path of a translated vertex is the concatenation of the paths. -/
theorem Vertex.path_append {t : P.FreeM Γ} (v : Vertex t) (w : Vertex (subterm t v)) :
    (v.append w).path = v.path ++ w.path := by
  refine FreeM.rec (motive := fun t ↦ ∀ (v : Vertex t) (w : Vertex (subterm t v)),
    (v.append w).path = v.path ++ w.path) (fun _ _ _ ↦ rfl) ?_ t v w
  intro a ts ih v w
  match v with
  | none => rfl
  | some ⟨b, v'⟩ => exact congrArg (List.cons _) (ih b v' w)

/-- Distinct vertices have distinct paths. -/
theorem Vertex.path_injective {t : P.FreeM Γ} : Function.Injective (Vertex.path (t := t)) := by
  refine FreeM.rec (motive := fun t ↦ Function.Injective (Vertex.path (t := t)))
    (fun _ _ _ _ ↦ rfl) ?_ t
  intro a ts ih v w h
  match v, w, h with
  | none, none, _ => rfl
  | none, some _, h => exact (List.cons_ne_nil _ _ h.symm).elim
  | some _, none, h => exact (List.cons_ne_nil _ _ h).elim
  | some ⟨b, v'⟩, some ⟨b', w'⟩, h =>
    obtain ⟨hb, hp⟩ := List.cons_eq_cons.mp h
    obtain rfl : b = b' := FinEnum.equiv.injective (Fin.ext hb)
    exact congrArg (fun x ↦ some (⟨b, x⟩ : (b : P.B a) × Vertex (ts b))) (ih b hp)

/-! ## The vertex of a path -/

/-- The vertex of a path at which the selection in a term's encoding succeeds. A position beyond
an operation's directions, at which the selection fails, gives the root. -/
def Vertex.ofPath (opCode : P.A → ℕ) (varCode : Γ → ℕ) (t : P.FreeM Γ) :
    (p : List ℕ) → (subtree? (encode opCode varCode t) p).isSome → Vertex t :=
  FreeM.rec (motive := fun t ↦
      (p : List ℕ) → (subtree? (encode opCode varCode t) p).isSome → Vertex t)
    (fun _ _ _ ↦ ⟨⟩)
    (fun a ts ih p h ↦ match p, h with
      | [], _ => none
      | i :: q, h =>
        if hi : i < FinEnum.card (P.B a) then
          some ⟨FinEnum.equiv.symm ⟨i, hi⟩, ih _ q
            (by rwa [subtree?_encode_cons opCode varCode a ts i hi] at h)⟩
        else none) t

/-- The path of the vertex of a path is that path. -/
theorem Vertex.path_ofPath (opCode : P.A → ℕ) (varCode : Γ → ℕ) (t : P.FreeM Γ) (p : List ℕ)
    (h : (subtree? (encode opCode varCode t) p).isSome) :
    (Vertex.ofPath opCode varCode t p h).path = p := by
  refine FreeM.rec (motive := fun t ↦ ∀ (p : List ℕ)
    (h : (subtree? (encode opCode varCode t) p).isSome),
      (Vertex.ofPath opCode varCode t p h).path = p) ?_ ?_ t p h
  · intro x p h
    match p, h with
    | [], _ => rfl
    | i :: q, h =>
      change (subtree? (RoseTree.node (2 * varCode x) []) (i :: q)).isSome = true at h
      rw [subtree?_cons, RoseTree.children_node] at h
      simp at h
  · intro a ts ih p h
    match p, h with
    | [], _ => rfl
    | i :: q, h =>
      by_cases hi : i < FinEnum.card (P.B a)
      · have e : Vertex.ofPath opCode varCode (.liftBind a ts) (i :: q) h =
            some ⟨FinEnum.equiv.symm ⟨i, hi⟩, Vertex.ofPath opCode varCode (ts _) q
              (by rwa [subtree?_encode_cons opCode varCode a ts i hi] at h)⟩ :=
          dite_eq_left_of_eq_true (eq_true hi)
        rw [e]
        change (FinEnum.equiv (FinEnum.equiv.symm ⟨i, hi⟩) : Fin _).val :: _ = _
        rw [Equiv.apply_symm_apply]
        exact congrArg (List.cons _) (ih _ q _)
      · rw [subtree?_encode_cons_of_le opCode varCode a ts i (Nat.not_lt.mp hi)] at h
        exact absurd h (by simp)

/-- The vertices of a term are the paths at which the selection in its encoding succeeds. -/
def Vertex.equivPath (opCode : P.A → ℕ) (varCode : Γ → ℕ) (t : P.FreeM Γ) :
    Vertex t ≃ {p : List ℕ // (subtree? (encode opCode varCode t) p).isSome} where
  toFun v := ⟨v.path, by rw [subtree?_encode_path]; rfl⟩
  invFun p := Vertex.ofPath opCode varCode t p.val p.property
  left_inv v := Vertex.path_injective (Vertex.path_ofPath opCode varCode t _ _)
  right_inv p := Subtype.ext (Vertex.path_ofPath opCode varCode t p.val p.property)

end Geb.Definition

end
