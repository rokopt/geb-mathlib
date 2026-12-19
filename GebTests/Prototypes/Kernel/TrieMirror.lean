/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebTests.Prototypes.Kernel.SerializeMirror

set_option doc.verso true

/-!
# The tries written in Geb

The finite maps written in Geb, {lit}`bootstrap/trie.geb`, in the Lean the bootstrap compiler
emits from its own source ({lit}`GebBoot`), satisfy the laws of a finite map: the empty trie gives
no name a value, and a trie in which a name is put with a value gives that name the value and
every other name the value it had. The names are compared as trees, whatever the digits that
divide them among the trie's nodes.

A trie is read and written along a path, the digits in base 16 of a name's characters from its
last character to its first. Reading follows the path by the children at the digits; writing
replaces the trie at each digit of the path by the trie written below it, and at the end adds an
entry before the entries there. A path read in a trie written along another path ends at the
entries written where the two paths are equal, and at the entries the trie had otherwise: the
digits of a character are below 16, the position of the entries, so writing along a path leaves
the entries of the nodes it passes unchanged.

## Main definitions

* {lit}`dig` — the digits of a character.
* {lit}`getPath`, {lit}`putPath` — reading a trie, and rewriting it, at a path of digits.

## Main statements

* {lit}`find_empty` — the empty trie gives no name a value.
* {lit}`find_put` — a name has the value it was last put with, and any other name the value it
  had.

## Tags

trie, finite map, agreement, mirror
-/

@[expose] public section

namespace GebTests.Prototypes.Kernel.TrieMirror

open Geb Geb.Kernel GebTests.Prototypes.Kernel.SerializeMirror
open scoped FinEnum

/-! ## Children by position -/

/-- The label of a leaf. -/
theorem label_leaf (n : ℕ) : (leaf n).label = n := rfl

/-- A tree's child at a position, the leaf of label zero beyond its children. -/
theorem child_eq (t i : Tree) : Const.child t i = t.children.getD i.label (leaf 0) := by
  rw [← RoseTree.node_label_children t]
  generalize t.children = cs
  change (if h : i.label < cs.length then cs.toArray[i.label] else leaf 0) = _
  split
  · rename_i h
    rw [RoseTree.children_node, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    rfl
  · rename_i h
    rw [RoseTree.children_node, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (Nat.le_of_not_lt h)]
    rfl

/-- The elements of a list before a position, the leaf of label zero where the list lacks one. -/
def pad (xs : List Tree) (i : ℕ) : List Tree := (List.range i).map fun j ↦ xs.getD j (leaf 0)

/-- The step of {lit}`setAt`'s iteration. -/
def cutStep (s : List Tree × List Tree) : List Tree × List Tree :=
  Const.lcase s.1 ([], leaf 0 :: s.2) fun y r ↦ (r, y :: s.2)

theorem repeat_cutStep (xs : List Tree) : ∀ i : ℕ,
    Nat.iterate cutStep i (xs, []) = (xs.drop i, (pad xs i).reverse) := by
  intro i
  refine Nat.rec rfl (fun i ih ↦ ?_) i
  change cutStep (Nat.iterate cutStep i (xs, [])) = (xs.drop (i + 1), (pad xs (i + 1)).reverse)
  rw [ih]
  unfold pad
  rw [List.range_succ, List.map_append, List.reverse_append, List.map_cons, List.map_nil,
    List.reverse_singleton, List.singleton_append]
  rcases h : xs.drop i with _ | ⟨y, r⟩
  · have hl : xs.length ≤ i := List.drop_eq_nil_iff.mp h
    rw [List.drop_eq_nil_of_le (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none hl]
    rfl
  · have hd : xs.drop (i + 1) = r := by rw [← List.drop_drop, h]; rfl
    have hg : xs.getD i (leaf 0) = y := by
      rw [List.getD_eq_getElem?_getD, ← List.head?_drop, h]
      rfl
    rw [hd, hg]
    rfl

theorem foldr_revApp : ∀ (L acc : List Tree),
    L.foldr (fun (y : Tree) (k : List Tree → List Tree) (a : List Tree) ↦ k (y :: a))
      (fun a ↦ a) acc = L.reverse ++ acc :=
  List.rec (fun _ ↦ rfl) fun y L ih acc ↦ by
    change L.foldr (β := List Tree → List Tree) _ _ (y :: acc) = _
    rw [ih, List.reverse_cons, List.append_assoc]
    rfl

theorem tail_eq (xs : List Tree) : GebBoot.«Prelude.tail» xs = xs.tail := by
  cases xs <;> rfl

/-- {lit}`setAt` replaces a list's element at a position. -/
theorem setAt_eq (xs : List Tree) (i : ℕ) (x : Tree) :
    GebBoot.«Trie.setAt» xs (leaf i) x = pad xs i ++ x :: xs.drop (i + 1) := by
  change (Nat.iterate cutStep i (xs, [])).2.foldr (β := List Tree → List Tree) _ _
    (x :: GebBoot.«Prelude.tail» (Nat.iterate cutStep i (xs, [])).1) = _
  rw [repeat_cutStep, foldr_revApp, List.reverse_reverse, tail_eq,
    List.tail_drop]

theorem length_pad (xs : List Tree) (i : ℕ) : (pad xs i).length = i := by
  rw [pad, List.length_map, List.length_range]

theorem getD_setAt (xs : List Tree) (i j : ℕ) (x : Tree) :
    (pad xs i ++ x :: xs.drop (i + 1)).getD j (leaf 0) =
      if j = i then x else xs.getD j (leaf 0) := by
  rcases Nat.lt_trichotomy j i with h | rfl | h
  · simp only [show j ≠ i by omega, ↓reduceIte, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by rw [length_pad]; exact h), pad, List.getElem?_map,
      List.getElem?_range h]
    rfl
  · simp only [↓reduceIte, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by rw [length_pad]), length_pad, Nat.sub_self]
    rfl
  · simp only [show j ≠ i by omega, ↓reduceIte, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by rw [length_pad]; omega), length_pad]
    obtain ⟨k, rfl⟩ : ∃ k, j = i + 1 + k := ⟨j - i - 1, by omega⟩
    rw [show i + 1 + k - i = k + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop]

/-- A tree with its child at a position replaced. -/
theorem child_setChild (t x : Tree) (i j : ℕ) :
    Const.child (GebBoot.«Trie.setChild» t (leaf i) x) (leaf j) =
      if j = i then x else Const.child t (leaf j) := by
  change Const.child (Const.node (leaf 0) (GebBoot.«Trie.setAt» t.children (leaf i) x)) _ = _
  rw [child_eq, child_eq, Const.node, RoseTree.children_node, setAt_eq]
  exact getD_setAt _ _ _ _

/-! ## The digits of a character -/

/-- The step of {lit}`tabulated`'s iteration. -/
def tabStep (f : Tree → Tree) (s : Tree × List Tree) : Tree × List Tree :=
  (Const.sub s.1 (leaf 1), f (Const.sub s.1 (leaf 1)) :: s.2)

theorem repeat_tabStep (f : Tree → Tree) (m : ℕ) : ∀ (k : ℕ) (l : List Tree),
    Nat.iterate (tabStep f) k (leaf (m + k), l) =
      (leaf m, (List.range' m k).map (fun i ↦ f (leaf i)) ++ l) := by
  intro k
  refine Nat.rec (fun l ↦ rfl) (fun k ih l ↦ ?_) k
  rw [repeat_succ', show tabStep f (leaf (m + (k + 1)), l) = (leaf (m + k), f (leaf (m + k)) :: l)
    from rfl, ih, List.range'_concat, List.map_append, List.append_assoc, Nat.one_mul]
  rfl

theorem child_tabulated (f : Tree → Tree) (c : Tree) :
    Const.child (GebBoot.«Trie.tabulated» f) c =
      if c.label < 256 then f (leaf c.label) else leaf 0 := by
  change Const.child (Const.node (leaf 0) (Nat.iterate (tabStep f) 256 (leaf (0 + 256), [])).2) c
    = _
  rw [repeat_tabStep, List.append_nil, child_eq, Const.node, RoseTree.children_node,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  split
  · rename_i h
    rw [List.getElem?_range' h, Nat.one_mul, Nat.zero_add]
    rfl
  · rename_i h
    rw [List.getElem?_eq_none (by rw [List.length_range']; omega)]
    rfl

/-- The position of a character's trie among a trie's children: its digits in base 16, those
of {lit}`0` for a character beyond the bytes. -/
def dig (c : Tree) : ℕ × ℕ := if c.label < 256 then (c.label / 16, c.label % 16) else (0, 0)

theorem dig_fst_lt (c : Tree) : (dig c).1 < 16 := by
  unfold dig
  split <;> omega

theorem child_hiAt (c : Tree) : Const.child GebBoot.«Trie.hiAt» c = leaf (dig c).1 := by
  change Const.child (GebBoot.«Trie.tabulated» fun x ↦ Const.div x (leaf 16)) c = _
  rw [child_tabulated, dig]
  split <;> rfl

theorem child_loAt (c : Tree) : Const.child GebBoot.«Trie.loAt» c = leaf (dig c).2 := by
  change Const.child (GebBoot.«Trie.tabulated» fun x ↦ Const.mod x (leaf 16)) c = _
  rw [child_tabulated, dig]
  split <;> rfl

/-! ## Paths -/

/-- The trie below a trie at the digits of a character. -/
def sub (t : Tree) (d : ℕ × ℕ) : Tree := Const.child (Const.child t (leaf d.1)) (leaf d.2)

/-- A trie with its trie at the digits of a character replaced. -/
def setSub (t : Tree) (d : ℕ × ℕ) (x : Tree) : Tree :=
  GebBoot.«Trie.setChild» t (leaf d.1)
    (GebBoot.«Trie.setChild» (Const.child t (leaf d.1)) (leaf d.2) x)

/-- The trie at a path of digits, the first digits outermost. -/
def getPath (t : Tree) (ds : List (ℕ × ℕ)) : Tree := ds.foldl sub t

/-- A trie with a rewriting applied to its trie at a path of digits. -/
def putPath (ds : List (ℕ × ℕ)) (f : Tree → Tree) : Tree → Tree :=
  ds.foldr (fun d g t ↦ setSub t d (g (sub t d))) f

theorem under_eq (c t : Tree) : GebBoot.«Trie.under» c t = sub t (dig c) := by
  change Const.child (Const.child t (Const.child GebBoot.«Trie.hiAt» c))
    (Const.child GebBoot.«Trie.loAt» c) = _
  rw [child_hiAt, child_loAt]
  rfl

theorem foldr_under (t : Tree) : ∀ cs : List Tree,
    cs.foldr GebBoot.«Trie.under» t = getPath t (cs.map dig).reverse :=
  List.rec rfl fun c cs ih ↦ by
    rw [List.foldr_cons, ih, under_eq, List.map_cons, List.reverse_cons, getPath, getPath,
      List.foldl_append]
    rfl

theorem sub_setSub (t x : Tree) (d e : ℕ × ℕ) :
    sub (setSub t d x) e = if e = d then x else sub t e := by
  unfold sub setSub
  rw [child_setChild]
  by_cases h1 : e.1 = d.1
  · simp only [h1, ↓reduceIte]
    rw [child_setChild]
    by_cases h2 : e.2 = d.2
    · simp only [↓reduceIte, show e = d from Prod.ext h1 h2]
    · simp only [h2, ↓reduceIte, show e ≠ d from fun h ↦ h2 (h ▸ rfl)]
  · simp only [h1, ↓reduceIte, show e ≠ d from fun h ↦ h1 (h ▸ rfl)]

/-- A trie with an entry before the entries at its end. -/
def addEntry (x u : Tree) : Tree :=
  GebBoot.«Trie.setChild» u (leaf 16)
    (Const.node (leaf 0) (x :: Const.children (Const.child u (leaf 16))))

/-- The entries at the end of a trie. -/
def ends (t : Tree) : List Tree := (Const.child t (leaf 16)).children

theorem ends_setSub (t x : Tree) (d : ℕ × ℕ) (hd : d.1 < 16) : ends (setSub t d x) = ends t := by
  unfold ends setSub
  rw [child_setChild]
  simp only [show (16 : ℕ) ≠ d.1 by omega, ↓reduceIte]

theorem sub_addEntry (x t : Tree) (e : ℕ × ℕ) (he : e.1 < 16) : sub (addEntry x t) e = sub t e := by
  unfold sub addEntry
  rw [child_setChild]
  simp only [show e.1 ≠ 16 by omega, ↓reduceIte]

theorem ends_addEntry (x t : Tree) : ends (addEntry x t) = x :: ends t := by
  unfold ends addEntry
  rw [child_setChild]
  simp only [↓reduceIte, Const.node, RoseTree.children_node]
  rfl

/-- The entries at a path of a trie in which an entry is added at a path. -/
theorem ends_putPath (x : Tree) : ∀ (es ds : List (ℕ × ℕ)) (t : Tree), (∀ e ∈ es, e.1 < 16) →
    (∀ d ∈ ds, d.1 < 16) →
    ends (getPath (putPath ds (addEntry x) t) es) =
      if es = ds then x :: ends (getPath t es) else ends (getPath t es) := by
  intro es
  refine List.rec (fun ds t _ hd ↦ ?_) (fun e es ih ds t he hd ↦ ?_) es
  · rcases ds with _ | ⟨d, ds⟩
    · exact ends_addEntry x t
    · simp only [reduceCtorEq, ↓reduceIte]
      exact ends_setSub _ _ _ (hd d List.mem_cons_self)
  · rcases ds with _ | ⟨d, ds⟩
    · simp only [reduceCtorEq, ↓reduceIte]
      change ends (getPath (sub (addEntry x t) e) es) = _
      rw [sub_addEntry _ _ _ (he e List.mem_cons_self)]
      rfl
    · change ends (getPath (sub (setSub t d (putPath ds (addEntry x) (sub t d))) e) es) = _
      rw [sub_setSub]
      by_cases h : e = d
      · subst h
        simp only [↓reduceIte, List.cons.injEq, true_and]
        exact ih ds (sub t e) (fun e' h' ↦ he e' (List.mem_cons_of_mem _ h'))
          (fun d' h' ↦ hd d' (List.mem_cons_of_mem _ h'))
      · simp only [h, ↓reduceIte, List.cons.injEq, false_and]
        rfl

/-! ## Finding and putting -/

/-- The step of {lit}`put`'s fold over a name's characters. -/
def putStep (c : Tree) (acc : (Tree → Tree) → Tree → Tree) (inner : Tree → Tree) :
    Tree → Tree :=
  acc fun t ↦
    GebBoot.«Trie.setChild» t (Const.child GebBoot.«Trie.hiAt» c)
      (GebBoot.«Trie.setChild» (Const.child t (Const.child GebBoot.«Trie.hiAt» c))
        (Const.child GebBoot.«Trie.loAt» c)
        (inner (Const.child (Const.child t (Const.child GebBoot.«Trie.hiAt» c))
          (Const.child GebBoot.«Trie.loAt» c))))

theorem foldr_putStep : ∀ (cs : List Tree) (inner : Tree → Tree),
    cs.foldr putStep (fun f ↦ f) inner = putPath (cs.map dig).reverse inner :=
  List.rec (fun _ ↦ rfl) fun c cs ih inner ↦ by
    change cs.foldr putStep (fun f ↦ f) _ = _
    rw [ih, List.map_cons, List.reverse_cons, putPath, putPath, List.foldr_append]
    refine congrArg (fun g ↦ List.foldr _ g _) (funext fun t ↦ ?_)
    rw [child_hiAt, child_loAt]
    rfl

/-- The entry of a name and a value. -/
def entry (n v : Tree) : Tree := Const.node (leaf 0) [n, v]

theorem put_eq (n v t : Tree) :
    GebBoot.«Trie.put» n v t = putPath (n.children.map dig).reverse (addEntry (entry n v)) t := by
  change n.children.foldr putStep (fun f ↦ f) (addEntry (entry n v)) t = _
  rw [foldr_putStep]

theorem find_eq (m t : Tree) :
    GebBoot.«Trie.find» m t =
      GebBoot.«Trie.valueIn» m (ends (getPath t (m.children.map dig).reverse)) := by
  change GebBoot.«Trie.valueIn» m (Const.child (m.children.foldr GebBoot.«Trie.under» t)
    (leaf 16)).children = _
  rw [foldr_under]
  rfl

theorem valueIn_cons (m n v : Tree) (es : List Tree) :
    GebBoot.«Trie.valueIn» m (entry n v :: es) =
      if m = n then GebBoot.«Prelude.some» v else GebBoot.«Trie.valueIn» m es := by
  change (if (Const.equal m (Const.child (entry n v) (leaf 0))).label ≠ 0 then
    GebBoot.«Prelude.some» (Const.child (entry n v) (leaf 1))
    else GebBoot.«Trie.valueIn» m es) = _
  have h0 : Const.child (entry n v) (leaf 0) = n := by rw [child_eq]; rfl
  have h1 : Const.child (entry n v) (leaf 1) = v := by rw [child_eq]; rfl
  rw [h0, h1, Const.equal]
  cases hd : decide (m = n)
  · simp only [of_decide_eq_false hd, ↓reduceIte]
    rfl
  · simp only [of_decide_eq_true hd, ↓reduceIte]
    rfl

theorem digs_lt (n : Tree) : ∀ e ∈ (n.children.map dig).reverse, e.1 < 16 := fun e he ↦ by
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp he)
  exact dig_fst_lt c

/-- A name has the value it was last put with, and any other name the value it had. -/
theorem find_put (m n v t : Tree) :
    GebBoot.«Trie.find» m (GebBoot.«Trie.put» n v t) =
      if m = n then GebBoot.«Prelude.some» v else GebBoot.«Trie.find» m t := by
  rw [find_eq, put_eq, ends_putPath _ _ _ _ (digs_lt m) (digs_lt n), find_eq]
  by_cases h : m = n
  · subst h
    simp only [↓reduceIte]
    rw [valueIn_cons]
    simp only [↓reduceIte]
  · simp only [h, ↓reduceIte]
    split
    · rw [valueIn_cons]
      simp only [h, ↓reduceIte]
    · rfl

theorem child_leaf_zero (i : Tree) : Const.child (leaf 0) i = leaf 0 := by
  rw [child_eq]
  rfl

/-- The empty trie gives no name a value. -/
theorem find_empty (m : Tree) :
    GebBoot.«Trie.find» m GebBoot.«Trie.empty» = GebBoot.«Prelude.none» := by
  rw [find_eq]
  have : ∀ ds, getPath (leaf 0) ds = leaf 0 := fun ds ↦ List.rec rfl (fun d ds ih ↦ by
    change getPath (sub (leaf 0) d) ds = _
    rw [sub, child_leaf_zero, child_leaf_zero, ih]) ds
  rw [GebBoot.«Trie.empty», this]
  rfl

/-- A name is given a value where it has none. -/
theorem putNew_eq (n v t : Tree) :
    GebBoot.«Trie.putNew» n v t =
      if (GebBoot.«Prelude.isSome» (GebBoot.«Trie.find» n t)).label ≠ 0 then t
      else GebBoot.«Trie.put» n v t := rfl

end GebTests.Prototypes.Kernel.TrieMirror

end
