/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebBoot
public import Geb.Prototypes.Kernel.ImageRetract

set_option doc.verso true

/-!
# The serializer written in Geb writes images

The serializer written in Geb, {lit}`bootstrap/serialize.geb`, in the Lean the bootstrap compiler
emits from its own source ({lit}`GebBoot`), writes the image {name}`Geb.Kernel.writeImage` writes,
as the tree {name}`Geb.Kernel.ofBytes` makes of its bytes, of every tree whose labels fit the
serialization ({name}`Geb.Packed.LabelsFit`), and so of every tree whose serialization has fewer
than {lit}`2 ^ 64` bits.

Each function of the serializer is related to a function on lists of bits or numbers. The digits
written in Geb, most significant first, reversed, are a number's low digits; the header of a node
is {name}`Geb.Packed.nodeBits`. The serializer writes a tree's bits by iterating, once for each of
the tree's nodes, a step that takes the next node from a work list, puts its children before the
rest, and adds its header reversed to the bits written; the bits are those of
{name}`Geb.Packed.treeBits`. It packs the bits into bytes by a right fold that adds each bit at its
weight to the byte under way, starting from the weight of the last bit within its byte, and emits
the byte at weight one; the bytes are those of the word-level serialization, by
{name}`Geb.Packed.encode_spec`, which states that the bits of that serialization are those of
{name}`Geb.Packed.treeBits` and that its bytes hold no bit beyond its count.

## Main definitions

* {lit}`digs` — a number's low digits in a base, least significant first.
* {lit}`bitsOf` — a tree's bits as leaves.
* {lit}`workStep`, {lit}`packStep` — the steps of the serializer's iteration and fold.

## Main statements

* {lit}`treeBits_eq` — the bits written in Geb are {name}`Geb.Packed.treeBits`.
* {lit}`packBits_lowBits` — the bits of a payload whose bytes hold no bit beyond its count pack
  into those bytes.
* {lit}`image_eq` — the serializer written in Geb writes {name}`Geb.Kernel.writeImage`'s image.

## Tags

serialization, image, agreement, mirror
-/

@[expose] public section

namespace GebTests.Prototypes.Kernel.SerializeMirror

open Geb Geb.Kernel Geb.Packed

/-! ## The prelude's lists -/

theorem repeat_succ' {α : Type} (f : α → α) :
    ∀ (n : ℕ) (a : α), Nat.iterate f (n + 1) a = Nat.iterate f n (f a) :=
  Nat.rec (fun _ ↦ rfl) fun n ih a ↦ by
    change f (Nat.iterate f (n + 1) a) = f (Nat.iterate f n (f a))
    rw [ih]

theorem length_eq : ∀ xs : List Tree, GebBoot.«Prelude.length» xs = leaf xs.length :=
  List.rec rfl fun _ xs ih ↦ by
    change Const.add (GebBoot.«Prelude.length» xs) (leaf 1) = _
    rw [ih]
    rfl

theorem append_eq (ys : List Tree) :
    ∀ xs : List Tree, GebBoot.«Prelude.append» xs ys = xs ++ ys :=
  List.rec rfl fun x xs ih ↦ by
    change x :: GebBoot.«Prelude.append» xs ys = _
    rw [ih]
    rfl

theorem replicate_eq (x : Tree) : ∀ n : ℕ,
    GebBoot.«Prelude.replicate» (leaf n) x = List.replicate n x :=
  Nat.rec rfl fun n ih ↦ by
    change x :: GebBoot.«Prelude.replicate» (leaf n) x = _
    rw [ih]
    rfl

/-- The step of {lit}`reverseIter`. -/
def revStep (s : List Tree × List Tree) : List Tree × List Tree :=
  Const.lcase s.1 s fun x r ↦ (r, x :: s.2)

theorem repeat_revStep (xs acc : List Tree) : ∀ n : ℕ,
    Nat.iterate revStep n (xs, acc) = (xs.drop n, (xs.take n).reverse ++ acc) := by
  intro n
  refine Nat.rec (by
    simp only [List.drop_zero, List.take_zero, List.reverse_nil, List.nil_append]; rfl)
    (fun n ih ↦ ?_) n
  change revStep (Nat.iterate revStep n (xs, acc)) = _
  rw [ih]
  rcases h : xs.drop n with _ | ⟨y, r⟩
  · have hl : xs.length ≤ n := List.drop_eq_nil_iff.mp h
    rw [List.drop_eq_nil_of_le (by omega), List.take_of_length_le hl,
      List.take_of_length_le (by omega)]
    rfl
  · have hd : xs.drop (n + 1) = r := by rw [← List.drop_drop, h]; rfl
    have ht : xs.take (n + 1) = xs.take n ++ [y] := by
      rw [List.take_add_one, ← List.head?_drop, h]
      rfl
    rw [hd, ht, List.reverse_append]
    rfl

theorem reverseIter_eq (xs : List Tree) : GebBoot.«Prelude.reverseIter» xs = xs.reverse := by
  change (Nat.iterate revStep (GebBoot.«Prelude.length» xs).label (xs, [])).2 = _
  rw [length_eq]
  change (Nat.iterate revStep xs.length (xs, [])).2 = _
  rw [repeat_revStep, List.take_length, List.append_nil]

/-! ## Digits -/

/-- The low digits of a number in a base, least significant first. -/
def digs (b k q : ℕ) : List ℕ := (List.range k).map fun i ↦ q / b ^ i % b

theorem digs_succ (b k q : ℕ) : digs b (k + 1) q = q % b :: digs b k (q / b) := by
  rw [digs, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.pow_zero, Nat.div_one]
  refine congrArg _ (List.map_congr_left fun i _ ↦ ?_)
  rw [Function.comp_apply, Nat.pow_succ', Nat.div_div_eq_div_mul]

/-- The step of {lit}`digitsMsb`. -/
def msbStep (b : Tree) (s : Tree × List Tree) : Tree × List Tree :=
  (Const.div s.1 b, Const.mod s.1 b :: s.2)

theorem repeat_msbStep (b : ℕ) : ∀ (k q : ℕ) (ds : List Tree),
    Nat.iterate (msbStep (leaf b)) k (leaf q, ds) =
      (leaf (q / b ^ k), (digs b k q).reverse.map leaf ++ ds) := by
  intro k
  refine Nat.rec (fun q ds ↦ ?_) (fun k ih q ds ↦ ?_) k
  · rw [Nat.pow_zero, Nat.div_one]
    rfl
  · rw [repeat_succ', show msbStep (leaf b) (leaf q, ds) = (leaf (q / b), leaf (q % b) :: ds)
      from rfl, ih, digs_succ, Nat.div_div_eq_div_mul, ← Nat.pow_succ', List.reverse_cons,
      List.map_append, List.append_assoc]
    rfl

theorem digitsMsb_eq (b q k : ℕ) :
    GebBoot.«Prelude.digitsMsb» (leaf b) (leaf q) (leaf k) = (digs b k q).reverse.map leaf := by
  change (Nat.iterate (msbStep (leaf b)) k (leaf q, [])).2 = _
  rw [repeat_msbStep, List.append_nil]

theorem lowDigits_eq (b q k : ℕ) :
    GebBoot.«Serialize.lowDigits» (leaf b) (leaf q) (leaf k) = (digs b k q).map leaf := by
  change GebBoot.«Prelude.reverseIter» (GebBoot.«Prelude.digitsMsb» _ _ _) = _
  rw [digitsMsb_eq, reverseIter_eq, ← List.map_reverse, List.reverse_reverse]

/-- The leaf of a bit. -/
def bitLeaf (x : Bool) : Tree := leaf x.toNat

theorem toNat_testBit (q i : ℕ) : (q.testBit i).toNat = q / 2 ^ i % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (q / 2 ^ i) with h | h <;> rw [h] <;> rfl

theorem lowBits_map (q k : ℕ) : (lowBits q k).map bitLeaf = (digs 2 k q).map leaf := by
  rw [lowBits, digs, List.map_map, List.map_map]
  refine List.map_congr_left fun i _ ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, bitLeaf, toNat_testBit]

theorem deltaBits_eq (n : ℕ) :
    GebBoot.«Serialize.deltaBits» (leaf n) = (natBits n).map bitLeaf := by
  change GebBoot.«Prelude.append» (GebBoot.«Prelude.replicate» (leaf (n + 1).log2.succ.log2)
    (leaf 0)) (leaf 1 :: GebBoot.«Prelude.append» (GebBoot.«Prelude.digitsMsb» (leaf 2)
      (leaf (n + 1).log2.succ) (leaf (n + 1).log2.succ.log2))
      (GebBoot.«Prelude.digitsMsb» (leaf 2) (leaf (n + 1))
        (leaf ((n + 1).log2.succ - 1)))) = _
  rw [append_eq, append_eq, replicate_eq, digitsMsb_eq, digitsMsb_eq, natBits,
    List.map_append, List.map_replicate, List.map_cons, List.map_append,
    List.map_reverse (f := bitLeaf), List.map_reverse (f := bitLeaf), lowBits_map, lowBits_map,
    Nat.succ_sub_one, ← List.map_reverse, ← List.map_reverse]
  rfl

theorem nodeBits_eq (k a : ℕ) :
    GebBoot.«Serialize.nodeBits» (leaf k) (leaf a) = (Packed.nodeBits k a).map bitLeaf := by
  change GebBoot.«Prelude.append» (GebBoot.«Prelude.replicate» (leaf k) (leaf 1))
    (leaf 0 :: GebBoot.«Prelude.append» (GebBoot.«Serialize.deltaBits» (leaf (a + 1).log2))
      (GebBoot.«Serialize.lowDigits» (leaf 2) (leaf (a + 1)) (leaf (a + 1).log2))) = _
  rw [append_eq, append_eq, replicate_eq, deltaBits_eq, lowDigits_eq, Packed.nodeBits,
    labelBits, List.map_append, List.map_replicate, List.map_cons, List.map_append, lowBits_map]
  rfl

/-! ## A tree's bits -/

/-- The number of a tree's nodes. -/
def cnt : Tree → ℕ := RoseTree.elim fun _ rs ↦ rs.sum + 1

theorem cnt_node (a : ℕ) (cs : List Tree) : cnt (RoseTree.node a cs) = (cs.map cnt).sum + 1 :=
  RoseTree.elim_node _ a cs

theorem foldr_add_leaves : ∀ ns : List ℕ,
    Const.foldr Const.add (leaf 0) (ns.map leaf) = leaf ns.sum :=
  List.rec rfl fun n ns ih ↦ by
    change Const.add (leaf n) (Const.foldr Const.add (leaf 0) (ns.map leaf)) = _
    rw [ih, List.sum_cons]
    rfl

theorem nodeCount_eq : ∀ t : Tree, GebBoot.«Serialize.nodeCount» t = leaf (cnt t) := by
  refine RoseTree.ind fun a cs ih ↦ ?_
  change RoseTree.elim (fun l rs ↦ Const.add (leaf 1) (Const.foldr Const.add (leaf 0) rs))
    (RoseTree.node a cs) = _
  rw [RoseTree.elim_node, cnt_node]
  have h : cs.map (RoseTree.elim fun l rs ↦ Const.add (leaf 1)
      (Const.foldr Const.add (leaf 0) rs)) = (cs.map cnt).map leaf := by
    rw [List.map_map]
    exact List.map_congr_left fun c hc ↦ ih c hc
  rw [h, foldr_add_leaves, Nat.add_comm]
  rfl

/-- A tree's bits as leaves. -/
def bitsOf (t : Tree) : List Tree := (Packed.treeBits t).map bitLeaf

theorem bitsOf_node (a : ℕ) (cs : List Tree) :
    bitsOf (RoseTree.node a cs) =
      (Packed.nodeBits cs.length a).map bitLeaf ++ cs.flatMap bitsOf := by
  rw [bitsOf, treeBits_node, List.map_append, List.map_flatten, List.map_map, List.flatMap]
  rfl

/-- The step of {lit}`treeBits`: the next node's children before the rest of the work list, and
its header reversed before the bits written. -/
def workStep (s : List Tree × List Tree) : List Tree × List Tree :=
  Const.lcase s.1 s fun nd rest ↦
    (GebBoot.«Prelude.append» (Const.children nd) rest,
      GebBoot.«Prelude.append»
        (GebBoot.«Prelude.reverseIter» (GebBoot.«Serialize.nodeBits» (Const.arity nd)
          (Const.label nd))) s.2)

theorem one_le_cnt (t : Tree) : 1 ≤ cnt t := by
  rw [← RoseTree.node_label_children t, cnt_node]
  omega

theorem workStep_node (a : ℕ) (cs ws acc : List Tree) : workStep (RoseTree.node a cs :: ws, acc) =
    (cs ++ ws, ((Packed.nodeBits cs.length a).map bitLeaf).reverse ++ acc) := by
  change (GebBoot.«Prelude.append» (Const.children (RoseTree.node a cs)) ws,
    GebBoot.«Prelude.append» (GebBoot.«Prelude.reverseIter» (GebBoot.«Serialize.nodeBits»
      (Const.arity (RoseTree.node a cs)) (Const.label (RoseTree.node a cs)))) acc) = _
  rw [Const.children, RoseTree.children_node,
    show Const.arity (RoseTree.node a cs) = leaf cs.length from rfl,
    show Const.label (RoseTree.node a cs) = leaf a from rfl, append_eq, append_eq,
    reverseIter_eq, nodeBits_eq]

theorem sum_cnt_le (a : ℕ) (cs ws : List Tree) (f : ℕ)
    (h : ((RoseTree.node a cs :: ws).map cnt).sum ≤ f + 1) : ((cs ++ ws).map cnt).sum ≤ f := by
  rw [List.map_cons, List.sum_cons, cnt_node] at h
  rw [List.map_append, List.sum_append]
  omega

theorem sum_cnt_pos (w : Tree) (ws : List Tree) (h : ((w :: ws).map cnt).sum ≤ 0) : False := by
  have := one_le_cnt w
  rw [List.map_cons, List.sum_cons] at h
  omega

theorem bitsOf_work (a : ℕ) (cs ws acc : List Tree) : ((cs ++ ws).flatMap bitsOf).reverse ++
    (((Packed.nodeBits cs.length a).map bitLeaf).reverse ++ acc) =
      ((RoseTree.node a cs :: ws).flatMap bitsOf).reverse ++ acc := by
  rw [List.flatMap_cons, bitsOf_node, List.flatMap_append, List.reverse_append,
    List.reverse_append, List.reverse_append, List.append_assoc, List.append_assoc,
    List.append_assoc]

/-- Iterating the step of {lit}`treeBits` as many times as the work list has nodes writes the
bits of the work list's trees, reversed. -/
theorem repeat_workStep : ∀ (f : ℕ) (ws acc : List Tree), (ws.map cnt).sum ≤ f →
    Nat.iterate workStep f (ws, acc) = ([], (ws.flatMap bitsOf).reverse ++ acc) := by
  intro f
  refine Nat.rec (fun ws acc h ↦ ?_) (fun f ih ws acc h ↦ ?_) f
  · rcases ws with _ | ⟨w, ws⟩
    · rfl
    · exact (sum_cnt_pos w ws h).elim
  · rw [repeat_succ']
    rcases ws with _ | ⟨w, ws⟩
    · exact ih [] acc (Nat.zero_le _)
    · obtain ⟨a, cs, rfl⟩ : ∃ a cs, w = RoseTree.node a cs :=
        ⟨w.label, w.children, (RoseTree.node_label_children w).symm⟩
      rw [workStep_node, ih (cs ++ ws) _ (sum_cnt_le a cs ws f h), bitsOf_work]

theorem treeBits_eq (t : Tree) : GebBoot.«Serialize.treeBits» t = bitsOf t := by
  change GebBoot.«Prelude.reverseIter»
    (Nat.iterate workStep (GebBoot.«Serialize.nodeCount» t).label ([t], [])).2 = _
  rw [nodeCount_eq]
  change GebBoot.«Prelude.reverseIter» (Nat.iterate workStep (cnt t) ([t], [])).2 = _
  rw [repeat_workStep _ _ _ (by simp only [List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, Nat.le_refl]), reverseIter_eq, List.append_nil,
    List.reverse_reverse, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-! ## Packing bits into bytes -/

/-- The step of {lit}`packBits`: a bit added to the byte under way at its weight, the byte
emitted at weight one. -/
def packStep (x : Tree) (s : Tree × (Tree × List Tree)) : Tree × (Tree × List Tree) :=
  if (Const.eq s.2.1 (leaf 1)).label ≠ 0 then
    (leaf 0, (leaf 128, Const.add s.1 (Const.mul x s.2.1) :: s.2.2))
  else
    (Const.add s.1 (Const.mul x s.2.1), (Const.div s.2.1 (leaf 2), s.2.2))

theorem packStep_one (c p : ℕ) (B : List Tree) :
    packStep (leaf c) (leaf p, leaf 1, B) = (leaf 0, leaf 128, leaf (p + c) :: B) := by
  change (leaf 0, (leaf 128, leaf (p + c * 1) :: B)) = _
  rw [Nat.mul_one]

theorem packStep_pow (c p j : ℕ) (B : List Tree) :
    packStep (leaf c) (leaf p, leaf (2 ^ (j + 1)), B) =
      (leaf (p + c * 2 ^ (j + 1)), leaf (2 ^ j), B) := by
  have h : (2 ^ (j + 1) == 1) = false := by
    rw [beq_eq_false_iff_ne, Nat.pow_succ]
    have := Nat.two_pow_pos j
    omega
  change (if (ofBool (2 ^ (j + 1) == 1)).label ≠ 0 then _ else _) = _
  rw [h]
  change (leaf (p + c * 2 ^ (j + 1)), leaf (2 ^ (j + 1) / 2), B) = _
  rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]

theorem bitLeaf_testBit_zero (v : ℕ) : bitLeaf (v.testBit 0) = leaf (v % 2) := by
  rw [bitLeaf, toNat_testBit_zero]

/-- A chunk of bits read from its last bit at the weight of that bit is emitted as one byte. -/
theorem foldr_chunk (B : List Tree) : ∀ j p v : ℕ,
    ((lowBits v (j + 1)).map bitLeaf).foldr packStep (leaf p, leaf (2 ^ j), B) =
      (leaf 0, leaf 128, leaf (p + v % 2 ^ (j + 1)) :: B) := by
  intro j
  refine Nat.rec (fun p v ↦ ?_) (fun j ih p v ↦ ?_) j
  · change packStep (bitLeaf (v.testBit 0)) (leaf p, leaf 1, B) = _
    rw [bitLeaf_testBit_zero, packStep_one]
    rfl
  · rw [lowBits_append v (j + 1) 1, List.map_append, List.foldr_append]
    change ((lowBits v (j + 1)).map bitLeaf).foldr packStep
      (packStep (bitLeaf ((v / 2 ^ (j + 1)).testBit 0)) (leaf p, leaf (2 ^ (j + 1)), B)) = _
    rw [bitLeaf_testBit_zero, packStep_pow, ih, Nat.pow_succ 2 (j + 1),
      mod_mul_of_pos _ _ _ (Nat.two_pow_pos _) (by decide),
      Nat.mul_comm (v / 2 ^ (j + 1) % 2), Nat.add_assoc, Nat.add_comm (2 ^ (j + 1) * _)]

theorem foldr_byte (x : UInt8) (j : ℕ) (hv : valOf [x] < 2 ^ (j + 1)) :
    ((lowBits (valOf [x]) (j + 1)).map bitLeaf).foldr packStep (leaf 0, leaf (2 ^ j), []) =
      (leaf 0, leaf 128, [x].map fun x ↦ leaf x.toNat) := by
  rw [foldr_chunk, Nat.mod_eq_of_lt hv, valOf_cons, valOf_nil, Nat.mul_zero, Nat.add_zero,
    Nat.zero_add]
  rfl

theorem div_byte (x : UInt8) (v : ℕ) : (x.toNat + 256 * v) / 2 ^ 8 = v := by
  rw [show (2 : ℕ) ^ 8 = 256 from rfl, Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt (UInt8.toNat_lt x), Nat.zero_add]

theorem mod_byte (x : UInt8) (v : ℕ) : (x.toNat + 256 * v) % 2 ^ (7 + 1) = x.toNat := by
  rw [show (2 : ℕ) ^ (7 + 1) = 256 from rfl, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (UInt8.toNat_lt x)]

theorem lt_of_byte (x : UInt8) (v m : ℕ) (hv : x.toNat + 256 * v < 2 ^ (8 + m)) : v < 2 ^ m := by
  have hp : (2 : ℕ) ^ (8 + m) = 256 * 2 ^ m := by rw [Nat.pow_add]
  exact lt_of_mul_lt_mul_left_nat (c := 256) (by omega)

theorem foldr_byte_cons (x : UInt8) (T : List UInt8) (m : ℕ)
    (ih : ((lowBits (valOf T) m).map bitLeaf).foldr packStep
      (leaf 0, leaf (2 ^ ((m - 1) % 8)), []) = (leaf 0, leaf 128, T.map fun x ↦ leaf x.toNat)) :
    ((lowBits (x.toNat + 256 * valOf T) (8 + m)).map bitLeaf).foldr packStep
      (leaf 0, leaf (2 ^ ((m - 1) % 8)), []) =
        (leaf 0, leaf 128, (x :: T).map fun x ↦ leaf x.toNat) := by
  rw [lowBits_append, List.map_append, List.foldr_append, div_byte, ih]
  refine (foldr_chunk _ 7 0 _).trans ?_
  rw [Nat.zero_add, mod_byte]
  rfl

/-- The bits of a nonempty well-formed payload pack into its bytes. -/
theorem foldr_bytes : ∀ (L : List UInt8) (n : ℕ), L.length = (n + 7) / 8 → valOf L < 2 ^ n →
    0 < n → ((lowBits (valOf L) n).map bitLeaf).foldr packStep
      (leaf 0, leaf (2 ^ ((n - 1) % 8)), []) = (leaf 0, leaf 128, L.map fun x ↦ leaf x.toNat) :=
  List.rec (fun n hs _ hn ↦ by rw [List.length_nil] at hs; exfalso; omega)
    fun x T ih n hs hv hn ↦ by
      rw [List.length_cons] at hs
      rcases T with _ | ⟨y, T'⟩
      · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
        rw [show (j + 1 - 1) % 8 = j by rw [List.length_nil] at hs; omega]
        exact foldr_byte x j hv
      · rw [List.length_cons] at hs
        obtain ⟨m, rfl⟩ : ∃ m, n = 8 + m := ⟨n - 8, by omega⟩
        rw [valOf_cons] at hv ⊢
        have hm := lt_of_byte x _ m hv
        rw [show (8 + m - 1) % 8 = (m - 1) % 8 by omega]
        exact foldr_byte_cons x _ m (ih m (by rw [List.length_cons]; omega) hm
          (by omega))

theorem repeat_double : ∀ k : ℕ,
    Nat.iterate (fun x ↦ Const.mul (leaf 2) x) k (leaf 1) = leaf (2 ^ k) :=
  Nat.rec rfl fun k ih ↦ by
    change Const.mul (leaf 2) (Nat.iterate (fun x ↦ Const.mul (leaf 2) x) k (leaf 1)) = _
    rw [ih, Nat.pow_succ, Nat.mul_comm]
    rfl

/-- {lit}`packBits` packs the bits of a well-formed payload into its bytes. -/
theorem packBits_lowBits (L : List UInt8) (n : ℕ) (hs : L.length = (n + 7) / 8)
    (hv : valOf L < 2 ^ n) :
    GebBoot.«Serialize.packBits» ((lowBits (valOf L) n).map bitLeaf) =
      L.map fun x ↦ leaf x.toNat := by
  change (((lowBits (valOf L) n).map bitLeaf).foldr packStep (leaf 0,
    Nat.iterate (fun x ↦ Const.mul (leaf 2) x) (Const.mod (Const.sub
      (GebBoot.«Prelude.length» ((lowBits (valOf L) n).map bitLeaf)) (leaf 1)) (leaf 8)).label
      (leaf 1), [])).2.2 = _
  rw [length_eq, List.length_map, lowBits_length]
  change (((lowBits (valOf L) n).map bitLeaf).foldr packStep (leaf 0,
    Nat.iterate (fun x ↦ Const.mul (leaf 2) x) ((n - 1) % 8) (leaf 1), [])).2.2 = _
  rw [repeat_double]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [List.eq_nil_of_length_eq_zero hs]
    rfl
  · rw [foldr_bytes L n hs hv hn]

/-! ## The image -/

theorem natBytes_map (n : ℕ) :
    (natBytes n).map (fun x ↦ leaf x.toNat) = (digs 256 8 n).map leaf := by
  rw [natBytes, digs, List.map_map, List.map_map]
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply, Nat.toUInt8_eq, UInt8.toNat_ofNat']
  rw [show (2 : ℕ) ^ 8 = 256 from rfl, Nat.mod_mod]

/-- The serializer written in Geb computes the image of a tree whose labels fit the
serialization. -/
theorem image_eq (t : Tree) (ht : LabelsFit t) :
    GebBoot.«Serialize.image» t = ofBytes (writeImage t) := by
  have hg := encode_spec t ht
  have hs : (encode t).bytes.data.toList.length = ((encode t).nbits + 7) / 8 := by
    rw [length_toList]
    exact hg.1.size
  change Const.node (leaf 0) (GebBoot.«Prelude.append»
    [leaf 71, leaf 69, leaf 66, leaf 75, leaf 2, leaf 1]
    (GebBoot.«Prelude.append» (GebBoot.«Serialize.lowDigits» (leaf 256)
      (GebBoot.«Prelude.length» (GebBoot.«Serialize.treeBits» t)) (leaf 8))
      (GebBoot.«Serialize.packBits» (GebBoot.«Serialize.treeBits» t)))) = _
  rw [treeBits_eq, append_eq, append_eq, length_eq, lowDigits_eq, bitsOf, List.length_map,
    ← hg.2, toList_eq, lowBits_length, packBits_lowBits _ _ hs hg.1.lt, ofBytes, writeImage_eq]
  change Const.node (leaf 0) _ = mk 0 ((imageHeader ++ (natBytes (encode t).nbits ++
    (encode t).bytes.data.toList)).map fun x ↦ leaf x.toNat)
  rw [List.map_append, List.map_append, natBytes_map]
  rfl

/-- The serializer written in Geb computes the image of a tree whose serialization has fewer
than {lit}`2 ^ 64` bits, the trees whose images {name}`Geb.Kernel.readImage` reads back. -/
theorem image_eq_of_lt (t : Tree) (h : (encode t).nbits < 2 ^ 64) :
    GebBoot.«Serialize.image» t = ofBytes (writeImage t) :=
  image_eq t (labelsFit_of_length t (by rwa [← nbits_encode]))

end GebTests.Prototypes.Kernel.SerializeMirror

end
