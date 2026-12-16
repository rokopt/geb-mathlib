/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import Geb.Prototypes.RoseTree.Packed
public import Mathlib.Tactic.Ring

set_option doc.verso true

/-!
# The bits a buffer holds

The bits of a byte buffer, as {name}`Geb.Packed.Buf.toList` lists them, are the low bits of
the number whose base-256 digits, least significant first, are the buffer's bytes. A buffer is
well formed when it holds as many bytes as its bit count needs and its bits beyond the count are
zero. This module states the writer of {name}`Geb.Packed.encode` in those terms: each write
appends bits to a well-formed buffer and keeps it well formed, and the serialization of a tree
holds the list {lit}`treeBits` of the tree's bits, a node's header followed by its children's
bits in order.

## Main definitions

* {lit}`valOf` — the number whose base-256 digits are a list of bytes.
* {lit}`Buf.Good` — a well-formed buffer.
* {lit}`lowBits` — the low bits of a number, least significant first.
* {lit}`natBits`, {lit}`labelBits`, {lit}`nodeBits`, {lit}`treeBits` — the bits written for a
  delta-coded number, a label, a node's header and a tree.
* {lit}`LabelsFit` — a tree whose labels' lengths are below {lit}`2 ^ 64`, the bound of the
  writer's delta code.

## Main statements

* {lit}`toList_eq` — the bits of a buffer are the low bits of its bytes' value.
* {lit}`Buf.Good.pushBits`, {lit}`toList_pushBits` — a write of a word's low bits.
* {lit}`encode_spec` — the serialization of a tree is well formed and holds the tree's bits.

## Implementation notes

The writer's loops, folds by {name}`Nat.fold`, are restated as functions of their iteration
count ({lit}`pushLow`, {lit}`onesLoop`, {lit}`revLoop`, {lit}`labelLoop`), whose successor
equations are {name}`Nat.fold_succ`. The arithmetic is carried out by {name}`Nat` lemmas of
the core library and by {lit}`omega`, since the order lemmas of mathlib's ordered semirings,
and the tactics that apply them, depend on {name}`Classical.choice` at {lit}`ℕ`.

## Tags

serialization, bit buffer, machine word, encoder
-/

@[expose] public section

namespace Geb.Packed

/-- The number whose base-256 digits, least significant first, are a list of bytes. -/
def valOf (l : List UInt8) : ℕ := l.foldr (fun b n ↦ b.toNat + 256 * n) 0

@[simp] theorem valOf_nil : valOf [] = 0 := rfl

@[simp] theorem valOf_cons (b : UInt8) (l : List UInt8) :
    valOf (b :: l) = b.toNat + 256 * valOf l := rfl

theorem valOf_append (l m : List UInt8) :
    valOf (l ++ m) = valOf l + 256 ^ l.length * valOf m :=
  List.rec (by simp) (fun b l ih ↦ by
    simp only [List.cons_append, valOf_cons, ih, List.length_cons, pow_succ]
    ring) l

theorem valOf_lt (l : List UInt8) : valOf l < 256 ^ l.length :=
  List.rec Nat.zero_lt_one (fun b l ih ↦ by
    rw [valOf_cons, List.length_cons, pow_succ, Nat.mul_comm _ 256]
    have := b.toNat_lt
    have : 256 * valOf l + 256 ≤ 256 * 256 ^ l.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ih
    omega) l

/-- The remainder modulo a product, through the remainder modulo its first factor. -/
theorem mod_mul_of_pos (x a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    x % (a * b) = x % a + a * (x / a % b) := by
  have hx : x = (x % a + a * (x / a % b)) + a * b * (x / a / b) := by
    have h1 := Nat.mod_add_div x a
    have h2 := Nat.mod_add_div (x / a) b
    calc x = x % a + a * (x / a) := h1.symm
      _ = x % a + a * (x / a % b + b * (x / a / b)) := by rw [h2]
      _ = _ := by rw [Nat.mul_add, Nat.mul_assoc]; omega
  have hlt : x % a + a * (x / a % b) < a * b := by
    have := Nat.mod_lt x ha
    have h3 : a * (x / a % b + 1) ≤ a * b := Nat.mul_le_mul_left a (Nat.mod_lt _ hb)
    rw [Nat.mul_succ] at h3
    omega
  conv_lhs => rw [hx]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Cancellation of a common left factor from a strict inequality of products. -/
theorem lt_of_mul_lt_mul_left_nat {a b c : ℕ} (h : c * a < c * b) : a < b :=
  Nat.lt_of_not_le fun h' ↦ Nat.not_lt.mpr (Nat.mul_le_mul_left c h') h

/-- The bits of {lit}`2 ^ k - 1`: the {lit}`k` lowest. -/
theorem testBit_pow_sub_one (k : ℕ) : ∀ j, (2 ^ k - 1).testBit j = decide (j < k) := by
  refine Nat.rec (fun j ↦ ?_) (fun k ih j ↦ ?_) k
  · rw [Nat.pow_zero, Nat.sub_self, Nat.zero_testBit]
    exact (decide_eq_false (Nat.not_lt_zero j)).symm
  have h : 2 ^ (k + 1) - 1 = 2 ^ 1 * (2 ^ k - 1) + 1 := by
    have := Nat.two_pow_pos k
    rw [Nat.pow_succ]; omega
  rw [h, Nat.testBit_two_pow_mul_add _ (by decide : 1 < 2 ^ 1)]
  rcases j with _ | j
  · simp only [Nat.zero_lt_one, ↓reduceIte]
    exact (decide_eq_true (Nat.zero_lt_succ k)).symm
  · rw [Nat.add_sub_cancel, ih]
    simp only [show ¬ (j + 1 < 1) by omega, ↓reduceIte]
    exact decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- The conjunction with {lit}`2 ^ k - 1` is the remainder modulo {lit}`2 ^ k`. -/
theorem and_pow_sub_one (v k : ℕ) : (v &&& 2 ^ k - 1) = v % 2 ^ k := by
  refine Nat.eq_of_testBit_eq fun j ↦ ?_
  rw [Nat.testBit_and, testBit_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]

theorem testBit_valOf (l : List UInt8) : ∀ i,
    (valOf l).testBit i = (l.getD (i / 8) 0).toNat.testBit (i % 8) :=
  List.rec (fun i ↦ by simp) (fun b l ih i ↦ by
    have hb : b.toNat < 2 ^ 8 := b.toNat_lt
    rw [valOf_cons, show (256 : ℕ) = 2 ^ 8 from rfl, Nat.add_comm,
      Nat.testBit_two_pow_mul_add _ hb]
    by_cases hi : i < 8
    · simp only [hi, ↓reduceIte, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, List.getD_cons_zero]
    · simp only [hi, ↓reduceIte]
      rw [ih]
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 8 := ⟨i - 8, by omega⟩
      simp only [Nat.add_sub_cancel, Nat.add_div_right _ (by decide : 0 < 8), Nat.add_mod_right,
        List.getD_cons_succ]) l

/-- A buffer whose bytes are as many as its bits need, the bits beyond its count zero. -/
structure Buf.Good (b : Buf) : Prop where
  size : b.bytes.size = (b.nbits + 7) / 8
  lt : valOf b.bytes.data.toList < 2 ^ b.nbits

/-- The low bits of a number, least significant first. -/
def lowBits (v n : ℕ) : List Bool := (List.range n).map v.testBit

/-- A byte of a buffer, by its list of bytes. -/
theorem get!_eq_getD (bs : ByteArray) (j : ℕ) : bs.get! j = bs.data.toList.getD j 0 := by
  simp only [ByteArray.get!, getElem!_def, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  rfl

theorem getBit_eq (b : Buf) (i : ℕ) :
    b.getBit i = (decide (i < b.nbits) && (valOf b.bytes.data.toList).testBit i) := by
  unfold Buf.getBit
  by_cases hi : i < b.nbits
  · simp only [hi, decide_true, Bool.true_and, testBit_valOf, get!_eq_getD]
    generalize b.bytes.data.toList.getD (i / 8) 0 = x
    rw [Nat.testBit, Bool.eq_iff_iff]
    have h8 : (i % 8).toUInt8.toNat % 8 = i % 8 := by
      rw [Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
    simp only [beq_iff_eq, bne_iff_ne, ne_eq, ← UInt8.toNat_inj, UInt8.toNat_and,
      UInt8.toNat_shiftRight, h8, Nat.and_one_is_mod, Nat.one_and_eq_mod_two, UInt8.toNat_one]
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  · simp only [hi, decide_false, Nat.toUInt8_eq, Bool.false_and]

/-- The bits of a buffer are the low bits of its bytes' value. -/
theorem toList_eq (b : Buf) :
    b.toList = lowBits (valOf b.bytes.data.toList) b.nbits := by
  unfold Buf.toList lowBits
  refine List.map_congr_left fun i hi ↦ ?_
  rw [getBit_eq]
  simp [List.mem_range.mp hi]

theorem mask_toNat (w : UInt64) (k : ℕ) (hk : k ≤ 64) :
    (Buf.mask w k).toNat = w.toNat % 2 ^ k := by
  unfold Buf.mask
  split_ifs with h
  · obtain rfl : k = 64 := by omega
    exact (Nat.mod_eq_of_lt w.toNat_lt).symm
  · have hk' : (1 <<< k.toUInt64 : UInt64).toNat = 2 ^ k := by
      rw [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat', UInt64.toNat_one,
        Nat.one_shiftLeft]
      rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 64)]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_of_lt Nat.one_lt_two (by omega))
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    rw [UInt64.toNat_and, UInt64.toNat_sub, UInt64.toNat_one, hk']
    rw [show (2 ^ 64 - 1 + 2 ^ k) % 2 ^ 64 = 2 ^ k - 1 by
      have : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_of_lt Nat.one_lt_two (by omega)
      omega]
    exact and_pow_sub_one _ _

theorem shiftRight_toNat (w : UInt64) (j : ℕ) (hj : j < 64) :
    (w >>> j.toUInt64).toNat = w.toNat / 2 ^ j := by
  rw [UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt hj]

/-- The loop of {name}`Buf.pushBits`: the low {lit}`n` bytes of a word pushed onto bytes. -/
def pushLow (w : UInt64) (bytes : ByteArray) (n : ℕ) : ByteArray :=
  Nat.fold n (fun i _ acc ↦ acc.push (w >>> (8 * i).toUInt64).toUInt8) bytes

theorem pushLow_succ (w : UInt64) (bytes : ByteArray) (n : ℕ) :
    pushLow w bytes (n + 1) = (pushLow w bytes n).push (w >>> (8 * n).toUInt64).toUInt8 :=
  Nat.fold_succ _ _ _

theorem toList_push (bs : ByteArray) (x : UInt8) :
    (bs.push x).data.toList = bs.data.toList ++ [x] := Array.toList_push

theorem length_toList (bs : ByteArray) : bs.data.toList.length = bs.size := Array.length_toList

/-- The bytes pushed by the loop of {name}`Buf.pushBits`: the low bytes of a word. -/
theorem pushLow_spec (w : UInt64) (bytes : ByteArray) : ∀ n, n ≤ 8 →
    (pushLow w bytes n).size = bytes.size + n ∧
      valOf (pushLow w bytes n).data.toList =
        valOf bytes.data.toList + 256 ^ bytes.size * (w.toNat % 256 ^ n) := by
  intro n
  refine Nat.rec (fun _ ↦ by simp [pushLow, Nat.mod_one]) (fun n ih hn ↦ ?_) n
  obtain ⟨h1, h2⟩ := ih (by omega)
  rw [pushLow_succ]
  refine ⟨by rw [ByteArray.size_push, h1]; omega, ?_⟩
  have hm : w.toNat % 256 ^ (n + 1) = w.toNat % 256 ^ n + 256 ^ n * (w.toNat / 256 ^ n % 256) := by
    rw [pow_succ]; exact mod_mul_of_pos _ _ _ (Nat.pow_pos (by decide)) (by decide)
  rw [toList_push, valOf_append, h2, length_toList, h1, valOf_cons, valOf_nil,
    UInt64.toNat_toUInt8, shiftRight_toNat w (8 * n) (by omega), hm,
    show 2 ^ (8 * n) = 256 ^ n by rw [pow_mul]; rfl, show (2 : ℕ) ^ 8 = 256 from rfl]
  ring

theorem pow256 (n : ℕ) : (256 : ℕ) ^ n = 2 ^ (8 * n) := by rw [pow_mul]; rfl

theorem two_pow_le_256 (k : ℕ) : 2 ^ k ≤ 256 ^ ((k + 7) / 8) := by
  rw [pow256]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem valOf_split (l : List UInt8) (n : ℕ) (hn : l.length = n + 1) :
    valOf l = valOf (l.take n) + 256 ^ n * (l.getD n 0).toNat := by
  conv_lhs => rw [← List.take_append_drop n l]
  rw [valOf_append, List.length_take, min_eq_left (by omega)]
  have h : n < l.length := by omega
  have : l.drop n = [l.getD n 0] := by
    rw [List.drop_eq_getElem_cons h, List.drop_eq_nil_of_le (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  simp [this]

theorem valOf_set_last (l : List UInt8) (n : ℕ) (hn : l.length = n + 1) (x : UInt8) :
    valOf (l.set n x) = valOf (l.take n) + 256 ^ n * x.toNat := by
  rw [valOf_split (l.set n x) n (by simp [hn])]
  have : (l.take n).set n x = l.take n := List.set_eq_of_length_le (by simp)
  simp [List.take_set, List.getD_eq_getElem?_getD, hn, this]

/-- The bytes, the word and the bits left after {name}`Buf.pushBits` fills a partial last
byte. -/
def pushParts (b : Buf) (w : UInt64) (k : ℕ) : ByteArray × UInt64 × ℕ :=
  let w := Buf.mask w k
  let off := b.nbits % 8
  if off = 0 then (b.bytes, w, k) else
    let idx := b.bytes.size - 1
    let room := 8 - off
    let taken := min room k
    let patched := b.bytes.get! idx ||| ((Buf.mask w taken).toUInt8 <<< off.toUInt8)
    (b.bytes.set! idx patched, w >>> taken.toUInt64, k - taken)

theorem pushBits_eq (b : Buf) (w : UInt64) (k : ℕ) :
    b.pushBits w k = ⟨pushLow (pushParts b w k).2.1 (pushParts b w k).1
      (((pushParts b w k).2.2 + 7) / 8), b.nbits + k⟩ := rfl

theorem pushBits_spec (b : Buf) (hb : b.Good) (w : UInt64) (k : ℕ) (hk : k ≤ 64) :
    (b.pushBits w k).nbits = b.nbits + k ∧
    (b.pushBits w k).bytes.size = (b.nbits + k + 7) / 8 ∧
    valOf (b.pushBits w k).bytes.data.toList =
      valOf b.bytes.data.toList + 2 ^ b.nbits * (w.toNat % 2 ^ k) := by
  obtain ⟨hs, hv⟩ := hb
  have hm := mask_toNat w k hk
  rw [pushBits_eq]
  refine ⟨rfl, ?_⟩
  by_cases hoff : b.nbits % 8 = 0
  · have hP : pushParts b w k = (b.bytes, Buf.mask w k, k) := by simp [pushParts, hoff]
    have hL := pushLow_spec (Buf.mask w k) b.bytes ((k + 7) / 8) (by omega)
    rw [hP]
    refine ⟨by rw [hL.1]; omega, ?_⟩
    rw [hL.2, hm, hs, pow256, show 8 * ((b.nbits + 7) / 8) = b.nbits by omega,
      Nat.mod_eq_of_lt ((Nat.mod_lt _ (Nat.two_pow_pos k)).trans_le (two_pow_le_256 k))]
  · -- the partial last byte, its bits below the offset, and the word's bits above it
    set off := b.nbits % 8 with hoff_def
    set sz := b.bytes.size with hsz
    set taken := min (8 - off) k with htaken
    set w0 := Buf.mask w k with hw0
    set l := b.bytes.data.toList with hl
    have hlen : l.length = (sz - 1) + 1 := by rw [hl, length_toList]; omega
    set y := l.getD (sz - 1) 0 with hy
    have hsplit := valOf_split l (sz - 1) hlen
    rw [← hy] at hsplit
    have hnb : b.nbits = 8 * (sz - 1) + off := by omega
    have hA : (2 : ℕ) ^ b.nbits = 256 ^ (sz - 1) * 2 ^ off := by rw [hnb, pow_add, pow256]
    have hy_lt : y.toNat < 2 ^ off := by
      refine Nat.lt_of_not_le fun hc ↦ ?_
      have : 256 ^ (sz - 1) * 2 ^ off ≤ 256 ^ (sz - 1) * y.toNat :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    set x := w0.toNat % 2 ^ taken with hx
    have hx_lt : x < 2 ^ taken := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hxo : x * 2 ^ off < 2 ^ 8 := by
      calc x * 2 ^ off < 2 ^ taken * 2 ^ off :=
            Nat.mul_lt_mul_of_pos_right hx_lt (Nat.two_pow_pos _)
        _ ≤ 2 ^ (8 - off) * 2 ^ off :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 2 ^ 8 := by rw [← pow_add]; congr 1; omega
    have hpatch : ((b.bytes.get! (sz - 1)) |||
        ((Buf.mask w0 taken).toUInt8 <<< off.toUInt8)).toNat = y.toNat + x * 2 ^ off := by
      rw [UInt8.toNat_or, UInt8.toNat_shiftLeft, UInt64.toNat_toUInt8,
        mask_toNat _ _ (by omega), get!_eq_getD, ← hl, ← hy, ← hx]
      have ho : off.toUInt8.toNat % 8 = off := by
        rw [Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
      rw [ho, Nat.mod_eq_of_lt (hx_lt.trans_le (Nat.pow_le_pow_right (by decide)
        (by omega : taken ≤ 8))), Nat.shiftLeft_eq, Nat.mod_eq_of_lt hxo, Nat.or_comm,
        ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hy_lt, Nat.shiftLeft_eq, Nat.add_comm]
    set patched := (b.bytes.get! (sz - 1)) ||| ((Buf.mask w0 taken).toUInt8 <<< off.toUInt8)
    have hP : pushParts b w k =
        (b.bytes.set! (sz - 1) patched, w0 >>> taken.toUInt64, k - taken) := by
      simp only [pushParts, show (b.nbits % 8 = 0) = False from eq_false hoff, ↓reduceIte]
      rfl
    set bs := b.bytes.set! (sz - 1) patched with hbs
    have hbs_size : bs.size = sz := ByteArray.size_set! _ _ _
    have hbs_val : valOf bs.data.toList = valOf (l.take (sz - 1)) + 256 ^ (sz - 1) *
        (y.toNat + x * 2 ^ off) := by
      rw [← hpatch, hbs, ← valOf_set_last l (sz - 1) hlen, hl]
      exact congrArg valOf Array.toList_set!
    have hL := pushLow_spec (w0 >>> taken.toUInt64) bs ((k - taken + 7) / 8) (by omega)
    rw [hP]
    refine ⟨by rw [hL.1, hbs_size]; omega, ?_⟩
    rw [hL.2, hbs_val, hbs_size, shiftRight_toNat _ _ (by omega), hsplit, hA, ← hm]
    have hw0_lt : w0.toNat < 2 ^ k := hm ▸ Nat.mod_lt _ (Nat.two_pow_pos k)
    have hkey : x + 2 ^ (8 - off) * (w0.toNat / 2 ^ taken % 256 ^ ((k - taken + 7) / 8)) =
        w0.toNat := by
      by_cases hc : k ≤ 8 - off
      · have ht : taken = k := by omega
        rw [hx, ht, Nat.div_eq_of_lt hw0_lt, Nat.mod_eq_of_lt hw0_lt]
        simp
      · have ht : taken = 8 - off := by omega
        have hq : w0.toNat / 2 ^ taken < 256 ^ ((k - taken + 7) / 8) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), pow256, ← pow_add]
          exact hw0_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.mod_eq_of_lt hq, hx, ← ht, Nat.mod_add_div]
    have hsz1 : (256 : ℕ) ^ sz = 256 ^ (sz - 1) * 2 ^ off * 2 ^ (8 - off) := by
      rw [mul_assoc, ← pow_add, show off + (8 - off) = 8 by omega,
        show (2 : ℕ) ^ 8 = 256 from rfl, ← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hsz1]
    calc _ = valOf (List.take (sz - 1) l) + 256 ^ (sz - 1) * y.toNat + 256 ^ (sz - 1) * 2 ^ off *
          (x + 2 ^ (8 - off) * (w0.toNat / 2 ^ taken % 256 ^ ((k - taken + 7) / 8))) := by ring
      _ = _ := by rw [hkey]

theorem lowBits_congr (a c k : ℕ) (h : ∀ j < k, a.testBit j = c.testBit j) :
    lowBits a k = lowBits c k :=
  List.map_congr_left fun j hj ↦ h j (List.mem_range.mp hj)

theorem lowBits_length (v k : ℕ) : (lowBits v k).length = k := by simp [lowBits]

theorem lowBits_add (v x n k : ℕ) (hv : v < 2 ^ n) :
    lowBits (v + 2 ^ n * x) (n + k) = lowBits v n ++ lowBits x k := by
  unfold lowBits
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun j hj ↦ ?_
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hv]
    simp only [List.mem_range.mp hj, ↓reduceIte]
  · refine List.map_congr_left fun j _ ↦ ?_
    simp only [Function.comp_apply]
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hv]
    simp only [show ¬ (n + j < n) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

theorem lowBits_mod (x k : ℕ) : lowBits (x % 2 ^ k) k = lowBits x k :=
  lowBits_congr _ _ _ fun j hj ↦ by rw [Nat.testBit_mod_two_pow]; simp [hj]

theorem Buf.Good.pushBits {b : Buf} (hb : b.Good) (w : UInt64) (k : ℕ) (hk : k ≤ 64) :
    (b.pushBits w k).Good := by
  obtain ⟨h1, h2, h3⟩ := pushBits_spec b hb w k hk
  refine ⟨by rw [h1, h2], ?_⟩
  rw [h3, h1, pow_add]
  have hx : w.toNat % 2 ^ k + 1 ≤ 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have := hb.lt
  have h4 := Nat.mul_le_mul_left (2 ^ b.nbits) hx
  rw [Nat.mul_succ] at h4
  omega

theorem toList_pushBits {b : Buf} (hb : b.Good) (w : UInt64) (k : ℕ) (hk : k ≤ 64) :
    (b.pushBits w k).toList = b.toList ++ lowBits w.toNat k := by
  obtain ⟨h1, -, h3⟩ := pushBits_spec b hb w k hk
  rw [toList_eq, toList_eq, h1, h3, lowBits_add _ _ _ _ hb.lt, lowBits_mod]

theorem toList_pushBit {b : Buf} (hb : b.Good) (x : Bool) :
    (b.pushBit x).toList = b.toList ++ [x] := by
  rw [Buf.pushBit, toList_pushBits hb _ _ (by decide)]
  cases x <;> rfl

theorem Buf.Good.pushBit {b : Buf} (hb : b.Good) (x : Bool) : (b.pushBit x).Good :=
  hb.pushBits _ _ (by decide)

theorem lowBits_append (v n k : ℕ) :
    lowBits v (n + k) = lowBits v n ++ lowBits (v / 2 ^ n) k := by
  unfold lowBits
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  simp [Nat.testBit_div_two_pow, Nat.add_comm]

theorem lowBits_ones (k : ℕ) (hk : k ≤ 64) :
    lowBits (0 - 1 : UInt64).toNat k = List.replicate k true := by
  refine List.ext_getElem (by simp [lowBits]) fun j h1 h2 ↦ ?_
  simp only [lowBits, List.getElem_map, List.getElem_range, List.getElem_replicate]
  rw [show (0 - 1 : UInt64).toNat = 2 ^ 64 - 1 from rfl, testBit_pow_sub_one]
  simp only [lowBits, List.length_map, List.length_range] at h1
  simp; omega

/-- The loop of {name}`Buf.pushOnes`: sixty-four ones at a time. -/
def onesLoop (b : Buf) (m : ℕ) : Buf := Nat.fold m (fun _ _ acc ↦ acc.pushBits (0 - 1) 64) b

theorem onesLoop_spec {b : Buf} (hb : b.Good) : ∀ m,
    (onesLoop b m).Good ∧ (onesLoop b m).toList = b.toList ++ List.replicate (64 * m) true := by
  intro m
  refine Nat.rec (by simp [onesLoop, hb]) (fun m ih ↦ ?_) m
  have hs : onesLoop b (m + 1) = (onesLoop b m).pushBits (0 - 1) 64 := Nat.fold_succ _ _ _
  rw [hs]
  refine ⟨ih.1.pushBits _ _ le_rfl, ?_⟩
  rw [toList_pushBits ih.1 _ _ le_rfl, ih.2, lowBits_ones _ le_rfl, List.append_assoc,
    ← List.replicate_add]
  congr 2

theorem pushOnes_spec {b : Buf} (hb : b.Good) (k : ℕ) :
    (b.pushOnes k).Good ∧ (b.pushOnes k).toList = b.toList ++ List.replicate k true := by
  have h := onesLoop_spec hb (k / 64)
  have hs : b.pushOnes k = (onesLoop b (k / 64)).pushBits (0 - 1) (k % 64) := rfl
  rw [hs]
  refine ⟨h.1.pushBits _ _ (by omega), ?_⟩
  rw [toList_pushBits h.1 _ _ (by omega), h.2, lowBits_ones _ (by omega), List.append_assoc,
    ← List.replicate_add]
  congr 2
  omega

/-- The loop of {name}`Buf.reverseBits`, over its first {lit}`m` positions. -/
def revLoop (w : UInt64) (k m : ℕ) : UInt64 :=
  Nat.fold m (fun i _ acc ↦ acc ||| (((w >>> i.toUInt64) &&& 1) <<< (k - 1 - i).toUInt64)) 0

theorem testBit_revLoop (w : UInt64) (k : ℕ) (hk : k ≤ 64) : ∀ m, m ≤ k → ∀ j,
    (revLoop w k m).toNat.testBit j =
      (decide (j < k) && decide (k - 1 - j < m) && w.toNat.testBit (k - 1 - j)) := by
  intro m
  refine Nat.rec (fun _ j ↦ by
    simp only [revLoop, Nat.fold_zero, UInt64.toNat_zero, Nat.zero_testBit, Nat.not_lt_zero,
      decide_false, Bool.and_false, Bool.false_and]) (fun m ih hm j ↦ ?_) m
  have hs : revLoop w k (m + 1) = revLoop w k m |||
      (((w >>> m.toUInt64) &&& 1) <<< (k - 1 - m).toUInt64) := Nat.fold_succ _ _ _
  rw [hs, UInt64.toNat_or, Nat.testBit_or, ih (by omega), UInt64.toNat_shiftLeft,
    UInt64.toNat_and, shiftRight_toNat _ _ (by omega), UInt64.toNat_one, Nat.toUInt64_eq,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k - 1 - m < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k - 1 - m < 64), Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    Nat.and_one_is_mod]
  by_cases hj : j = k - 1 - m
  · subst hj
    have : (w.toNat / 2 ^ m % 2).testBit 0 = w.toNat.testBit m := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one,
        Nat.one_and_eq_mod_two, Nat.mod_mod, Nat.mod_two_bne_zero]
    simp only [Nat.sub_self, this]
    rw [show k - 1 - (k - 1 - m) = m by omega]
    rw [decide_eq_false (Nat.lt_irrefl m), decide_eq_true (show k - 1 - m ≥ k - 1 - m from
      Nat.le_refl _), decide_eq_true (Nat.lt_succ_self m), decide_eq_true (show k - 1 - m < 64 by
      omega), decide_eq_true (show k - 1 - m < k by omega)]
    cases w.toNat.testBit m <;> rfl
  · rcases Nat.lt_or_gt_of_ne hj with h | h
    · simp only [show ¬ j ≥ k - 1 - m by omega, decide_false, Bool.and_false, Bool.false_and,
        Bool.or_false]
      have h1 : ¬ k - 1 - j < m := by omega
      have h2 : ¬ k - 1 - j < m.succ := by omega
      simp only [h1, decide_false, Bool.and_false, Bool.false_and, h2]
    · have : (w.toNat / 2 ^ m % 2).testBit (j - (k - 1 - m)) = false := by
        rw [Nat.testBit_eq_false_of_lt]
        exact (Nat.mod_lt _ (by decide)).trans_le (Nat.le_self_pow (by omega) 2)
      simp only [this, Bool.and_false, Bool.or_false]
      by_cases hjk : j < k
      · have : decide (k - 1 - j < m) = decide (k - 1 - j < m.succ) :=
          decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        rw [this]
      · simp only [hjk, decide_false, Bool.false_and]

theorem lowBits_reverseBits (w : UInt64) (k : ℕ) (hk : k ≤ 64) :
    lowBits (Buf.reverseBits w k).toNat k = (lowBits w.toNat k).reverse := by
  refine List.ext_getElem (by simp [lowBits]) fun j h1 h2 ↦ ?_
  simp only [lowBits, List.length_map, List.length_range] at h1
  have hr : Buf.reverseBits w k = revLoop w k k := rfl
  simp only [lowBits, List.getElem_map, List.getElem_range, List.getElem_reverse, hr,
    testBit_revLoop w k hk k le_rfl, List.length_map, List.length_range]
  simp [h1]; omega

theorem toList_pushBitsRev {b : Buf} (hb : b.Good) (w : UInt64) (k : ℕ) (hk : k ≤ 64) :
    (b.pushBitsRev w k).toList = b.toList ++ (lowBits w.toNat k).reverse := by
  rw [Buf.pushBitsRev, toList_pushBits hb _ _ hk, lowBits_reverseBits _ _ hk]

theorem Buf.Good.pushBitsRev {b : Buf} (hb : b.Good) (w : UInt64) (k : ℕ) (hk : k ≤ 64) :
    (b.pushBitsRev w k).Good := hb.pushBits _ _ hk

theorem lowBits_zero (k : ℕ) : lowBits 0 k = List.replicate k false := by
  refine List.ext_getElem (by simp [lowBits]) fun j _ _ ↦ ?_
  simp [lowBits]

/-- The loop of {name}`writeLabel`: a number's bits sixty-four at a time. -/
def labelLoop (m : ℕ) (b : Buf) (i : ℕ) : Buf :=
  Nat.fold i (fun i _ acc ↦ acc.pushBits (m >>> (64 * i)).toUInt64 64) b

theorem toNat_shift (m j : ℕ) : (m >>> j).toUInt64.toNat % 2 ^ 64 = m / 2 ^ j % 2 ^ 64 := by
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.mod_mod]

theorem labelLoop_spec (m : ℕ) {b : Buf} (hb : b.Good) : ∀ i,
    (labelLoop m b i).Good ∧ (labelLoop m b i).toList = b.toList ++ lowBits m (64 * i) := by
  intro i
  refine Nat.rec (by simp [labelLoop, hb, lowBits]) (fun i ih ↦ ?_) i
  have hs : labelLoop m b (i + 1) = (labelLoop m b i).pushBits (m >>> (64 * i)).toUInt64 64 :=
    Nat.fold_succ _ _ _
  rw [hs]
  refine ⟨ih.1.pushBits _ _ le_rfl, ?_⟩
  rw [toList_pushBits ih.1 _ _ le_rfl, ih.2, ← lowBits_mod ((m >>> (64 * i)).toUInt64.toNat) 64,
    toNat_shift, lowBits_mod,
    List.append_assoc, ← lowBits_append, Nat.mul_succ]

/-- The bits of a label below its sentinel, least significant first. -/
def labelBits (a : ℕ) : List Bool := lowBits (a + 1) (a + 1).log2

theorem writeLabel_spec {b : Buf} (hb : b.Good) (a : ℕ) :
    (writeLabel b a).Good ∧ (writeLabel b a).toList = b.toList ++ labelBits a := by
  have h := labelLoop_spec (a + 1) hb ((a + 1).log2 / 64)
  have hs : writeLabel b a = (labelLoop (a + 1) b ((a + 1).log2 / 64)).pushBits
      ((a + 1) >>> (64 * ((a + 1).log2 / 64))).toUInt64 ((a + 1).log2 % 64) := rfl
  rw [hs]
  refine ⟨h.1.pushBits _ _ (by omega), ?_⟩
  rw [toList_pushBits h.1 _ _ (by omega), h.2, ← lowBits_mod (((a + 1) >>> (64 * ((a + 1).log2 /
    64))).toUInt64.toNat), ← Nat.mod_mod_of_dvd _
    (Nat.pow_dvd_pow 2 (by omega : (a + 1).log2 % 64 ≤ 64)), toNat_shift, Nat.mod_mod_of_dvd _
    (Nat.pow_dvd_pow 2 (by omega : (a + 1).log2 % 64 ≤ 64)), lowBits_mod, List.append_assoc,
    ← lowBits_append, labelBits]
  congr 2
  omega

/-- The Elias delta code of a length: the size of its size in unary zeros and a one, then the
size and the length plus one below their leading ones, most significant first. -/
def natBits (n : ℕ) : List Bool :=
  List.replicate (n + 1).log2.succ.log2 false ++
    true :: ((lowBits (n + 1).log2.succ (n + 1).log2.succ.log2).reverse ++
      (lowBits (n + 1) (n + 1).log2).reverse)

theorem log2_lt_64 (n : ℕ) (h : n + 1 < 2 ^ 64) : (n + 1).log2 < 64 :=
  (Nat.log2_lt (by omega)).mpr h

theorem writeNat_spec {b : Buf} (hb : b.Good) (n : ℕ) (hn : n + 1 < 2 ^ 64) :
    (writeNat b n).Good ∧ (writeNat b n).toList = b.toList ++ natBits n := by
  have hl := log2_lt_64 n hn
  have hz : (n + 1).log2.succ.log2 ≤ 64 :=
    (Nat.log2_le_self _).trans (by omega)
  have hs : ((n + 1).log2 + 1).toUInt64.toNat = (n + 1).log2 + 1 := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  have hm : (n + 1).toUInt64.toNat = n + 1 := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  have h1 := hb.pushBits 0 _ hz
  have h2 := h1.pushBit true
  have h3 := h2.pushBitsRev ((n + 1).log2 + 1).toUInt64 _ hz
  refine ⟨h3.pushBitsRev _ _ (by omega), ?_⟩
  unfold writeNat
  simp only
  rw [toList_pushBitsRev h3 _ _ (by omega), toList_pushBitsRev h2 _ _ hz, toList_pushBit h1,
    toList_pushBits hb _ _ hz, hs, hm, show (0 : UInt64).toNat = 0 from rfl, lowBits_zero,
    natBits, Nat.add_sub_cancel]
  simp

/-- One node's header: its arity in unary and a zero, its label's length and its label. -/
def nodeBits (k a : ℕ) : List Bool :=
  List.replicate k true ++ false :: (natBits (a + 1).log2 ++ labelBits a)

theorem writeNode_spec {b : Buf} (hb : b.Good) (k a : ℕ) (ha : (a + 1).log2 + 1 < 2 ^ 64) :
    (writeNode b k a).Good ∧ (writeNode b k a).toList = b.toList ++ nodeBits k a := by
  have h1 := pushOnes_spec hb k
  have h2 := h1.1.pushBit false
  have h3 := writeNat_spec h2 (a + 1).log2 ha
  have h4 := writeLabel_spec h3.1 a
  refine ⟨h4.1, ?_⟩
  rw [writeNode, h4.2, h3.2, toList_pushBit h1.1, h1.2, nodeBits]
  simp

/-- The bits of a tree in preorder, each node's header before its children's. -/
def treeBits : Geb.RoseTree ℕ → List Bool :=
  Geb.RoseTree.elim fun a bs ↦ nodeBits bs.length a ++ bs.flatten

@[simp] theorem treeBits_node (a : ℕ) (cs : List (Geb.RoseTree ℕ)) :
    treeBits (Geb.RoseTree.node a cs) = nodeBits cs.length a ++ (cs.map treeBits).flatten := by
  simp [treeBits]

/-- Every label of a tree has a length whose successor is below {lit}`2^64`, as the header of
its node writes that length's delta code in machine words. -/
def LabelsFit : Geb.RoseTree ℕ → Prop :=
  Geb.RoseTree.elim fun a ps ↦ (a + 1).log2 + 1 < 2 ^ 64 ∧ ∀ p ∈ ps, p

theorem labelsFit_node (a : ℕ) (cs : List (Geb.RoseTree ℕ)) :
    LabelsFit (Geb.RoseTree.node a cs) ↔ (a + 1).log2 + 1 < 2 ^ 64 ∧ ∀ c ∈ cs, LabelsFit c := by
  rw [LabelsFit, Geb.RoseTree.elim_node, List.forall_mem_map]

theorem foldl_encode (cs : List (Geb.RoseTree ℕ))
    (h : ∀ c ∈ cs, ∀ b : Buf, b.Good →
      (encodeInto c b).Good ∧ (encodeInto c b).toList = b.toList ++ treeBits c) :
    ∀ b : Buf, b.Good → ((cs.map encodeInto).foldl (fun b k ↦ k b) b).Good ∧
      ((cs.map encodeInto).foldl (fun b k ↦ k b) b).toList =
        b.toList ++ (cs.map treeBits).flatten := by
  refine List.rec (fun _ b hb ↦ by simp [hb]) (fun c cs ih h b hb ↦ ?_) cs h
  have hc := h c List.mem_cons_self b hb
  have := ih (fun c' hc' ↦ h c' (List.mem_cons_of_mem _ hc')) _ hc.1
  simp only [List.map_cons, List.foldl_cons, List.flatten_cons] at this ⊢
  rw [this.2, hc.2, List.append_assoc]
  exact ⟨this.1, rfl⟩

theorem encodeInto_spec : ∀ t, LabelsFit t → ∀ b : Buf, b.Good →
    (encodeInto t b).Good ∧ (encodeInto t b).toList = b.toList ++ treeBits t := by
  refine Geb.RoseTree.ind fun a cs ih hfit b hb ↦ ?_
  rw [labelsFit_node] at hfit
  have hn := writeNode_spec hb cs.length a hfit.1
  have hf := foldl_encode cs (fun c hc ↦ ih c hc (hfit.2 c hc)) _ hn.1
  have he : encodeInto (Geb.RoseTree.node a cs) b =
      (cs.map encodeInto).foldl (fun b k ↦ k b) (writeNode b cs.length a) := by
    delta encodeInto
    rw [Geb.RoseTree.elim_node, List.length_map]
  rw [he, treeBits_node]
  refine ⟨hf.1, ?_⟩
  rw [hf.2, hn.2, List.append_assoc]

theorem empty_good : Buf.empty.Good := ⟨rfl, by simp [Buf.empty]⟩

theorem toList_empty : Buf.empty.toList = [] := rfl

/-- The word-level serialization holds the bits of the tree in preorder. -/
theorem encode_spec (t : Geb.RoseTree ℕ) (ht : LabelsFit t) :
    (encode t).Good ∧ (encode t).toList = treeBits t := by
  have := encodeInto_spec t ht _ empty_good
  rw [toList_empty, List.nil_append] at this
  exact this

end Geb.Packed

end
