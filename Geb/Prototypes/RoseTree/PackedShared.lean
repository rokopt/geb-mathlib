/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import Geb.Mathlib.Data.FinEnum
public import Geb.Mathlib.Data.W.Basic
public import Geb.Prototypes.RoseTree.Packed

set_option doc.verso true

/-!
# Reading and writing trees that share equal subtrees

The serialization at word level writes a tree whole, so that a subtree occurring many times is
written, and read by {name}`Geb.Packed.decode`, once for each occurrence. This module reads the
same bits to the same tree, but keeps one copy of each distinct subtree: a node is looked up,
by its label and the numbers of its children among the distinct subtrees read before it, in a
table of those subtrees (hash-consing), and a node already in the table is the table's copy.
The tree is the same, and the memory it holds is that of its distinct subtrees. The reader
keeps a cursor into the buffer and a stack of the nodes open, as {name}`Geb.Packed.run` does;
it gives the tree {name}`Geb.Packed.decode` gives for every buffer whose count is below
{lit}`2 ^ 64`, the bound of an image's count, by proof ({lit}`PackedSharedEq.lean`). The
serialization of a tree held so is written from a stack of the trees still to write, a node at a
time, rather than through a closure for each occurrence of each node, and agrees with
{name}`Geb.Packed.encode` by test. A tree computed from a tree held so need not itself be held so;
{lit}`Packed.sharing` gives it as a copy from the same table, compared with the tree, so that it
is equal to it by proof.

## Main definitions

* {lit}`Packed.decodeShared` — the tree a buffer holds, when it holds exactly one, each of its
  distinct subtrees held once.
* {lit}`Packed.sharing` — a tree as itself, each of its distinct subtrees held once.
* {lit}`Packed.encodeStreamed` — the serialization, a node at a time from a stack.

## Tags

serialization, decoder, sharing, hash-consing
-/

@[expose] public section

namespace Geb.Packed

open Geb.RoseTree (node)
open scoped FinEnum

/-- A tree read, with its number among the distinct subtrees read. -/
abbrev Numbered := ℕ × Geb.RoseTree ℕ

/-- The distinct subtrees read, each by its label and its children's numbers: a hash table of
separate chaining, its buckets doubled when the subtrees outnumber them. -/
structure Shared where
  /-- The number of subtrees held. -/
  size : ℕ
  /-- The buckets, each a list of keys and their subtrees. -/
  buckets : Array (List ((ℕ × List ℕ) × Numbered))

namespace Shared

/-- The bucket of a key in a table of a number of buckets. -/
def bucket (n : ℕ) (key : ℕ × List ℕ) : ℕ := (hash key).toNat % n

/-- The empty table. -/
def empty : Shared := ⟨0, Array.replicate 1024 []⟩

/-- The subtree a table holds for a key. -/
def find? (t : Shared) (key : ℕ × List ℕ) : Option Numbered :=
  (t.buckets[bucket t.buckets.size key]!).lookup key

/-- The buckets of a table spread over a number of buckets. -/
def spread (bs : Array (List ((ℕ × List ℕ) × Numbered))) (n : ℕ) :
    Array (List ((ℕ × List ℕ) × Numbered)) :=
  bs.foldl (fun acc l ↦ l.foldl (fun acc e ↦ acc.modify (bucket n e.1) (e :: ·)) acc)
    (Array.replicate n [])

/-- A table with a key added, its buckets doubled when the subtrees outnumber them. -/
def insert (t : Shared) (key : ℕ × List ℕ) (v : Numbered) : Shared :=
  let bs := if t.buckets.size ≤ t.size then spread t.buckets (2 * t.buckets.size) else t.buckets
  ⟨t.size + 1, bs.modify (bucket bs.size key) ((key, v) :: ·)⟩

/-- The table's copy of the node of a label over subtrees it holds, with its number, and the
table, which holds the node added where it did not. -/
def place (t : Shared) (label : ℕ) (cs : List Numbered) : Numbered × Shared :=
  let key := (label, cs.map (·.1))
  match t.find? key with
  | some n => (n, t)
  | none =>
    let n := (t.size, node label (cs.map (·.2)))
    (n, t.insert key n)

/-- The copy of a node, its children those done, most recent first, and those still to copy, for
the open nodes above it, each a label, its children still to copy and those done. -/
partial def copyFrom (t : Shared) (label : ℕ) (todo : List (Geb.RoseTree ℕ))
    (done : List Numbered) (stack : List (ℕ × List (Geb.RoseTree ℕ) × List Numbered)) :
    Option (Geb.RoseTree ℕ) :=
  match todo with
  | c :: cs => copyFrom t c.label c.children [] ((label, cs, done) :: stack)
  | [] =>
    let (n, t) := t.place label done.reverse
    match stack with
    | [] => some n.2
    | (l, cs, ds) :: rest => copyFrom t l cs (n :: ds) rest

end Shared

/-- A tree as itself, each of its distinct subtrees held once: the copy that a table of its
subtrees gives, kept where it is equal to the tree. -/
def sharing (t : Geb.RoseTree ℕ) : Geb.RoseTree ℕ :=
  match Shared.empty.copyFrom t.label t.children [] [] with
  | some copy => if copy = t then copy else t
  | none => t

/-- Sharing changes no tree. -/
@[simp] theorem sharing_eq (t : Geb.RoseTree ℕ) : sharing t = t := by
  unfold sharing
  split
  · exact ite_eq_right_iff.mpr id
  · rfl

/-- A node open on the reader's stack: its label, the number of its children still to read,
and those read, most recent first. -/
structure SharedFrame where
  /-- The label. -/
  label : ℕ
  /-- The number of children still to read. -/
  remaining : ℕ
  /-- The children read so far, most recent first. -/
  done : List Numbered

/-- The number of one bits from a position before the first zero bit, and the position after
that zero; a bit beyond the count reads as zero. -/
def countOnes (b : Buf) (i : ℕ) : ℕ × ℕ := Id.run do
  let mut j := i
  for _ in [i:b.nbits] do
    if b.getBit j then j := j + 1 else break
  return (j - i, j + 1)

/-- The number of zero bits from a position before the first one bit, and the position after
that one, or none where no one bit follows within the count. -/
def countZeros (b : Buf) (i : ℕ) : Option (ℕ × ℕ) := Id.run do
  let mut j := i
  for _ in [i:b.nbits] do
    if b.getBit j then break else j := j + 1
  return if j < b.nbits then some (j - i, j + 1) else none

/-- A field of a number of bits, least significant first, sixty-four at a time. -/
def readField (b : Buf) (i k : ℕ) : ℕ :=
  Nat.fold ((k + 63) / 64) (fun w _ acc ↦
    acc ||| ((b.readBits (i + 64 * w) (min 64 (k - 64 * w))).toNat <<< (64 * w))) 0

/-- A node's header from a position, as {name}`Geb.Packed.writeNode` writes it: its arity, its
label and the position after it, or none where the header passes the count. -/
def readHeader (b : Buf) (i : ℕ) : Option (ℕ × ℕ × ℕ) := do
  let (arity, i) := countOnes b i
  let (z, i) ← countZeros b i
  -- Wider fields give a label longer than any buffer, which the reader rejects too.
  if 64 < z then none
  let s := (1 <<< z) + (b.readBitsRev i z).toNat
  let i := i + z
  if 64 < s - 1 then none
  let len := (1 <<< (s - 1)) + (b.readBitsRev i (s - 1)).toNat - 1
  let i := i + (s - 1)
  let label := readField b i len + (1 <<< len) - 1
  let i := i + len
  if i ≤ b.nbits then some (arity, label, i) else none

/-- The decoder sharing equal subtrees: the tree a buffer holds, when it holds exactly one,
ending at the buffer's count. A node read is the table's copy where the table holds one, and
is added to the table otherwise; a leaf closes the open nodes whose last child it completes. -/
def decodeShared (b : Buf) : Option (Geb.RoseTree ℕ) := Id.run do
  let mut i := 0
  let mut tbl := Shared.empty
  let mut stack : List SharedFrame := []
  -- Each node read moves the position past its header, so the count bounds the nodes.
  for _ in [0:b.nbits + 1] do
    let some (arity, label, j) := readHeader b i | return none
    i := j
    if arity ≠ 0 then
      stack := ⟨label, arity, []⟩ :: stack
      continue
    let mut cur : ℕ × List Numbered := (label, [])
    for _ in [0:stack.length + 1] do
      let (t, tbl') := tbl.place cur.1 cur.2
      tbl := tbl'
      match stack with
      | [] => return if i = b.nbits then some t.2 else none
      | f :: rest =>
        if f.remaining = 1 then
          stack := rest
          cur := (f.label, (t :: f.done).reverse)
        else
          stack := { f with remaining := f.remaining - 1, done := t :: f.done } :: rest
          break
  return none

/-- The serialization of trees from a stack of them, appended to a buffer: each tree's node
written before its children and the trees after it, as {name}`Geb.Packed.encodeInto` writes
them, a node at a time. -/
partial def encodeStack (b : Buf) : List (Geb.RoseTree ℕ) → Buf
  | [] => b
  | t :: rest => encodeStack (writeNode b t.children.length t.label) (t.children ++ rest)

/-- The serialization into a buffer, as {name}`Geb.Packed.encode` writes it, holding no more than
the stack of the trees still to write: the encoder of {name}`Geb.Packed.encodeInto` builds a
closure for each node, of a memory that of the tree written whole. -/
def encodeStreamed (t : Geb.RoseTree ℕ) : Buf := encodeStack Buf.empty [t]

end Geb.Packed

end
