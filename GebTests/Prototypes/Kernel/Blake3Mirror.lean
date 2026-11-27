/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebMirror.Blake3
public meta import GebMirror.Blake3 -- shake: keep
meta import GebMeta -- shake: keep

set_option doc.verso true in
/-!
# The hash written in Geb computes BLAKE3

The hash written in Geb, {lit}`bootstrap/blake3.geb`, in the Lean the bootstrap compiler emits from
it ({lit}`GebMirror.Blake3`), is {name}`Geb.Blake3.hash` at every list of bytes, each byte the leaf
of its value. The words of 32 bits written in Geb are natural numbers, and the exclusive or, the
rotations and the addition modulo {lit}`2^32` written by arithmetic on them are the operations on
{name}`UInt32` at their values. A word of the state of the compression function is related to a
word of 32 bits where it is congruent to it modulo {lit}`2^32`: the high word of the counter is
written in Geb without that reduction, and the state's words are read only through the exclusive
or and the addition, which reduce. The iterations written in Geb are the folds over ranges and
over the indexed prefixes of lists that the host binding writes, and a list's pieces written by a
right fold that numbers its elements from the end are those the host binding takes by position.

The function the Lean the compiler emits binds to the hash written in Geb
({name}`Geb.Blake3.Accelerate.hashRun`) is therefore the hash written in Geb, at every argument.

## Main definitions

* {lit}`W`, {lit}`Bt`, {lit}`Oe` — a word, a byte, and a compression not yet made, as the trees of
  the hash written in Geb.
* {lit}`RW` — a tree is the leaf of a number congruent to a word modulo {lit}`2^32`.
* {lit}`chunks` — a list's consecutive pieces of a size, at least one.

## Main statements

* {lit}`compress_eq` — the compression function written in Geb is the host binding's.
* {lit}`pieces_eq` — a list's pieces written in Geb are those the host binding takes.
* {lit}`blake3_agrees` — the hash written in Geb agrees with the host binding at every list of
  bytes.
* {lit}`blake3_accel`, {lit}`blake3_shadow` — the functions bound to the hash written in Geb are
  that hash.

## References

* {citeKey}`OConnorAumassonNevesWilcoxOHearn2020` — the specification of BLAKE3.

## Tags

hash, BLAKE3, acceleration, agreement, mirror
-/

set_option doc.verso true

@[expose] public section

open GebMirror.Blake3

namespace GebTests.Prototypes.Kernel.Blake3Mirror

open Geb Geb.Kernel
open scoped FinEnum

/-! Lists. -/

/-- The label of a leaf. -/
@[simp] theorem label_leaf (n : ℕ) : (leaf n).label = n := rfl

/-- The mirror's concatenation of lists. -/
@[simp] theorem append_eq (xs ys : List Tree) : «Prelude.append» xs ys = xs ++ ys :=
  xs.rec rfl fun _ _ ih ↦ congrArg (List.cons _) ih

/-- The mirror's list of one element. -/
@[simp] theorem single_eq (x : Tree) : «Prelude.single» x = [x] := rfl

/-- The mirror's length of a list. -/
@[simp] theorem length_eq (xs : List Tree) : «Prelude.length» xs = leaf xs.length :=
  xs.rec rfl fun _ _ ih ↦ by
    simp only [«Prelude.length», Const.foldr, List.foldr_cons] at ih ⊢
    rw [ih]
    rfl

/-- The mirror's element of a list at a position, the leaf of label zero when out of range. -/
theorem at_eq (xs : List Tree) (i : ℕ) : «Prelude.at» xs (leaf i) = xs.getD i (leaf 0) := by
  change (if h : i < xs.length then xs.toArray[i] else leaf 0) = xs.getD i (leaf 0)
  split
  · simp_all
  · rename_i h
    simp [List.getElem?_eq_none (Nat.le_of_not_lt h)]

/-- The mirror's element at a position of a list's image under a function sending a default to
the leaf of label zero. -/
theorem at_map {β : Type} (f : β → Tree) (d : β) (hd : f d = leaf 0) (xs : List β) (i : ℕ) :
    «Prelude.at» (xs.map f) (leaf i) = f (xs.getD i d) := by
  rw [at_eq, ← hd]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[i]? <;> rfl

/-- The mirror's elements of a list at the positions of a list. -/
theorem pick_eq (xs : List Tree) (is : List ℕ) :
    «Blake3.pick» xs (is.map leaf) = is.map fun i ↦ xs.getD i (leaf 0) :=
  is.rec rfl fun i is ih ↦ by
    simp only [«Blake3.pick», Const.foldr, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih, at_eq]

/-- The step of the mirror's replacement of an element, the position counted down from the end. -/
def putStep (i w : Tree) (x : Tree) (s : Tree × List Tree) : Tree × List Tree :=
  let k := Const.sub s.1 (leaf 1)
  (k, (if (Const.eq k i).label ≠ 0 then w else x) :: s.2)

/-- The mirror's replacement, counted from a position: each element numbered from it, the one at
the position replaced. -/
theorem foldr_putStep (i : ℕ) (w : Tree) (xs : List Tree) :
    ∀ m : ℕ, xs.foldr (putStep (leaf i) w) (leaf (m + xs.length), []) =
      (leaf m, (xs.zipIdx m).map fun p ↦ if p.2 = i then w else p.1) :=
  xs.rec (fun _ ↦ rfl) fun x xs ih m ↦ by
    rw [List.foldr_cons, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm, ih (m + 1)]
    simp only [putStep, Const.sub, Const.eq, label_leaf, ofBool, Nat.add_sub_cancel,
      List.zipIdx_cons, List.map_cons]
    by_cases h : m = i <;> simp [h]

/-- The mirror's replacement of an element of a list. -/
theorem put_eq (xs : List Tree) (i : ℕ) (w : Tree) : «Blake3.put» xs (leaf i) w = xs.set i w := by
  have h := foldr_putStep i w xs 0
  rw [Nat.zero_add] at h
  change (xs.foldr (putStep (leaf i) w) («Prelude.length» xs, [])).2 = _
  rw [length_eq, h]
  refine List.ext_getElem (by simp) fun j h₁ h₂ ↦ ?_
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem_set]
  by_cases hj : j = i
  · simp [hj]
  · simp [hj, Ne.symm hj]

/-! Words of 32 bits. -/

/-- A word as the leaf of its value. -/
def W (w : UInt32) : Tree := leaf w.toNat

/-- Words as the leaves of their values. -/
abbrev Ws (ws : List UInt32) : List Tree := ws.map W

/-- A tree is the leaf of a number congruent to a word modulo {lit}`2^32`. -/
def RW (t : Tree) (w : UInt32) : Prop := ∃ n, t = leaf n ∧ n % 2 ^ 32 = w.toNat

/-- A word's leaf is related to the word. -/
theorem rw_W (w : UInt32) : RW (W w) w := ⟨w.toNat, rfl, Nat.mod_eq_of_lt w.toNat_lt⟩

/-- A number's leaf is related to the word of its value modulo {lit}`2^32`. -/
theorem rw_nat (n : ℕ) : RW (leaf n) n.toUInt32 := ⟨n, rfl, by simp⟩

/-- The leaf of label zero is related to the word zero. -/
theorem rw_zero : RW (leaf 0) 0 := rw_W 0

/-- The step of the mirror's exclusive or: the two numbers' bits not yet combined, the result so
far and the weight of the next bit. -/
def xorStep (s : Tree × Tree × Tree × Tree) : Tree × Tree × Tree × Tree :=
  (Const.div s.1 (leaf 2), Const.div s.2.1 (leaf 2),
    Const.add s.2.2.1 (Const.mul s.2.2.2
      (Const.mod (Const.add (Const.mod s.1 (leaf 2)) (Const.mod s.2.1 (leaf 2))) (leaf 2))),
    Const.mul s.2.2.2 (leaf 2))

/-- The exclusive or of two numbers' lowest bits is their sum's parity. -/
theorem xor_mod_two (a b : ℕ) : (a ^^^ b) % 2 = (a % 2 + b % 2) % 2 := by
  have h := Nat.xor_mod_two_pow (a := a) (b := b) (n := 1)
  rw [Nat.pow_one] at h
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> rw [ha, hb] <;> rfl

/-- A number modulo {lit}`2^(k+1)`: its remainder modulo {lit}`2^k` and its bit {lit}`k`. Core's
{lit}`Nat.mod_pow_succ` states it of every base, through a lemma that depends on
{lit}`Classical.choice`. -/
theorem mod_two_pow_succ (x k : ℕ) : x % 2 ^ (k + 1) = x % 2 ^ k + 2 ^ k * (x / 2 ^ k % 2) := by
  have hr := Nat.mod_lt x (Nat.two_pow_pos k)
  have e : x % 2 ^ k + 2 ^ k * (x / 2 ^ k % 2) + 2 ^ (k + 1) * (x / 2 ^ k / 2) = x := by
    conv_rhs => rw [← Nat.div_add_mod x (2 ^ k)]
    conv_rhs => rw [← Nat.div_add_mod (x / 2 ^ k) 2]
    rw [Nat.pow_succ, Nat.mul_add, Nat.mul_assoc]
    omega
  conv_lhs => rw [← e]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with h | h <;>
    rw [h, Nat.pow_succ] <;> omega

/-- The mirror's exclusive or after a number of steps: the numbers shifted by it, and the
exclusive or of their bits below it. -/
theorem repeat_xorStep (a b : ℕ) (k : ℕ) :
    Nat.repeat xorStep k (leaf a, leaf b, leaf 0, leaf 1) =
      (leaf (a / 2 ^ k), leaf (b / 2 ^ k), leaf ((a ^^^ b) % 2 ^ k), leaf (2 ^ k)) :=
  Nat.rec (by simp [Nat.repeat, Nat.mod_one]) (fun k ih ↦ by
    rw [Nat.repeat, ih]
    simp only [xorStep, Const.div, Const.add, Const.mul, Const.mod, label_leaf]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [Nat.pow_succ, Nat.div_div_eq_div_mul]
    · simp [Nat.pow_succ, Nat.div_div_eq_div_mul]
    · simp only
      rw [mod_two_pow_succ, Nat.xor_div_two_pow, xor_mod_two]
    · simp [Nat.pow_succ]) k

/-- The mirror's exclusive or of two words, the exclusive or of their values modulo
{lit}`2^32`. -/
theorem xor_eq (a b : ℕ) : «Blake3.xor» (leaf a) (leaf b) = leaf (a % 2 ^ 32 ^^^ b % 2 ^ 32) := by
  change (Nat.repeat xorStep 32 (leaf a, leaf b, leaf 0, leaf 1)).2.2.1 = _
  rw [repeat_xorStep, Nat.xor_mod_two_pow]

/-- The mirror's exclusive or of trees related to words is the leaf of the words' exclusive or. -/
theorem xor_rw {s t : Tree} {x y : UInt32} (hs : RW s x) (ht : RW t y) :
    «Blake3.xor» s t = W (x ^^^ y) := by
  obtain ⟨a, rfl, ha⟩ := hs
  obtain ⟨b, rfl, hb⟩ := ht
  rw [xor_eq, ha, hb, W, UInt32.toNat_xor]

/-- The mirror's addition modulo {lit}`2^32` of trees related to words is the leaf of the words'
sum. -/
theorem addw_rw {s t : Tree} {x y : UInt32} (hs : RW s x) (ht : RW t y) :
    «Blake3.addw» s t = W (x + y) := by
  obtain ⟨a, rfl, ha⟩ := hs
  obtain ⟨b, rfl, hb⟩ := ht
  change leaf ((a + b) % 4294967296) = leaf (x + y).toNat
  rw [UInt32.toNat_add, ← ha, ← hb, ← Nat.add_mod]
  rfl

/-- The mirror's exclusive or of two words' leaves. -/
@[simp] theorem xor_W (x y : UInt32) : «Blake3.xor» (W x) (W y) = W (x ^^^ y) :=
  xor_rw (rw_W x) (rw_W y)

/-- The mirror's addition modulo {lit}`2^32` of two words' leaves. -/
@[simp] theorem addw_W (x y : UInt32) : «Blake3.addw» (W x) (W y) = W (x + y) :=
  addw_rw (rw_W x) (rw_W y)

/-- A number below {lit}`2^32` rotated right by {lit}`n` bits, as the sum of its quotient by
{lit}`2^n` and its remainder raised to the high bits. -/
theorem rotr_nat (x n : ℕ) (hx : x < 2 ^ 32) (hn : n ≤ 32) :
    x >>> n ||| x <<< (32 - n) % 2 ^ 32 = x / 2 ^ n + x % 2 ^ n * 2 ^ (32 - n) := by
  have hp : (2 : ℕ) ^ 32 = 2 ^ n * 2 ^ (32 - n) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hn]
  have hq : x / 2 ^ n < 2 ^ (32 - n) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n), Nat.mul_comm, ← hp]
    exact hx
  rw [Nat.shiftLeft_eq, hp, Nat.mul_mod_mul_right, Nat.shiftRight_eq_div_pow, Nat.or_comm,
    ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hq, Nat.shiftLeft_eq, Nat.add_comm]

/-- The mirror's rotation of a word's leaf, given the powers of two of the rotation, is the
host binding's. -/
theorem rotr_W (x s : UInt32) (n : ℕ) (hs : s.toNat % 32 = n) (ht : (32 - s).toNat % 32 = 32 - n)
    (hn : n ≤ 32) :
    «Blake3.rotr» (W x) (leaf (2 ^ n)) (leaf (2 ^ (32 - n))) = W (Blake3.rotr x s) := by
  change leaf (x.toNat / 2 ^ n + x.toNat % 2 ^ n * 2 ^ (32 - n)) = leaf (Blake3.rotr x s).toNat
  rw [Blake3.rotr, UInt32.toNat_or, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft, hs, ht,
    rotr_nat x.toNat n x.toNat_lt hn]

/-- The mirror's rotation of the quarter-round by 16 bits. -/
@[simp] theorem rotr16 (x : UInt32) :
    «Blake3.rotr» (W x) (leaf 65536) (leaf 65536) = W (Blake3.rotr x 16) :=
  rotr_W x 16 16 (by decide) (by decide) (by decide)

/-- The mirror's rotation of the quarter-round by 12 bits. -/
@[simp] theorem rotr12 (x : UInt32) :
    «Blake3.rotr» (W x) (leaf 4096) (leaf 1048576) = W (Blake3.rotr x 12) :=
  rotr_W x 12 12 (by decide) (by decide) (by decide)

/-- The mirror's rotation of the quarter-round by 8 bits. -/
@[simp] theorem rotr8 (x : UInt32) :
    «Blake3.rotr» (W x) (leaf 256) (leaf 16777216) = W (Blake3.rotr x 8) :=
  rotr_W x 8 8 (by decide) (by decide) (by decide)

/-- The mirror's rotation of the quarter-round by 7 bits. -/
@[simp] theorem rotr7 (x : UInt32) :
    «Blake3.rotr» (W x) (leaf 128) (leaf 33554432) = W (Blake3.rotr x 7) :=
  rotr_W x 7 7 (by decide) (by decide) (by decide)

/-! The state of the compression function. -/

/-- A list of trees is related to a list of words: of the same length, and each tree related to
the word at its position, the leaf of label zero to the word zero beyond the end. -/
def RL (xs : List Tree) (ws : List UInt32) : Prop :=
  xs.length = ws.length ∧ ∀ i, RW (xs.getD i (leaf 0)) (ws.getD i 0)

/-- Words' leaves are related to the words. -/
theorem rl_Ws (ws : List UInt32) : RL (Ws ws) ws := by
  refine ⟨List.length_map _, fun i ↦ ?_⟩
  have h : (Ws ws).getD i (leaf 0) = W (ws.getD i 0) := by
    change (ws.map W).getD i (W 0) = _
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ws[i]? <;> rfl
  rw [h]
  exact rw_W _

/-- Related lists with a related element replaced are related. -/
theorem rl_set {xs : List Tree} {ws : List UInt32} (h : RL xs ws) (i : ℕ) {t : Tree} {w : UInt32}
    (ht : RW t w) : RL (xs.set i t) (ws.set i w) := by
  refine ⟨by simp [h.1], fun j ↦ ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, ← h.1]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i < xs.length
    · simpa [hi] using ht
    · simpa [hi] using rw_zero
  · simpa [hij, List.getD_eq_getElem?_getD] using h.2 j

/-- Related lists concatenated are related. -/
theorem rl_append {xs ys : List Tree} {ws vs : List UInt32} (h : RL xs ws) (h' : RL ys vs) :
    RL (xs ++ ys) (ws ++ vs) := by
  refine ⟨by simp [h.1, h'.1], fun j ↦ ?_⟩
  by_cases hj : j < xs.length
  · have hw : j < ws.length := h.1 ▸ hj
    simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hj,
      List.getElem?_append_left hw] using h.2 j
  · have hw : ws.length ≤ j := h.1 ▸ Nat.le_of_not_lt hj
    simpa [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt hj),
      List.getElem?_append_right hw, h.1] using h'.2 (j - ws.length)

/-- A related element before related lists. -/
theorem rl_cons {t : Tree} {w : UInt32} (ht : RW t w) {xs : List Tree} {ws : List UInt32}
    (h : RL xs ws) : RL (t :: xs) (w :: ws) :=
  rl_append (xs := [t]) (ws := [w])
    ⟨rfl, fun i ↦ by
      rcases i with _ | i
      · exact ht
      · simpa [List.getD_eq_getElem?_getD] using rw_zero⟩ h

/-- The mirror's quarter-round on a related state with two words' leaves is related to the host
binding's. -/
theorem g_rel {xs : List Tree} {st : List UInt32} (h : RL xs st) (a b c d : ℕ) (mx my : UInt32) :
    RL («Blake3.g» xs (leaf a) (leaf b) (leaf c) (leaf d) (W mx) (W my))
      (Blake3.g st a b c d mx my) := by
  simp only [«Blake3.g», at_eq, put_eq]
  rw [addw_rw (h.2 a) (h.2 b)]
  simp only [addw_W]
  rw [xor_rw (h.2 d) (rw_W _)]
  simp only [rotr16]
  rw [addw_rw (h.2 c) (rw_W _), xor_rw (h.2 b) (rw_W _)]
  simp only [rotr12, rotr8, rotr7, addw_W, xor_W]
  exact rl_set (rl_set (rl_set (rl_set h a (rw_W _)) b (rw_W _)) c (rw_W _)) d (rw_W _)

/-- The mirror's element of words' leaves at a position. -/
@[simp] theorem at_W (ws : List UInt32) (i : ℕ) :
    «Prelude.at» (Ws ws) (leaf i) = W (Blake3.wordAt ws i) :=
  at_map W 0 rfl ws i

/-- The mirror's round on a related state with a block of words' leaves is related to the host
binding's. -/
theorem round_rel {xs : List Tree} {st : List UInt32} (h : RL xs st) (m : List UInt32) :
    RL («Blake3.round» xs (Ws m)) (Blake3.round st m) := by
  simp only [«Blake3.round», at_W, Blake3.round]
  exact g_rel (g_rel (g_rel (g_rel (g_rel (g_rel (g_rel (g_rel h _ _ _ _ _ _) _ _ _ _ _ _) _ _ _ _
    _ _) _ _ _ _ _ _) _ _ _ _ _ _) _ _ _ _ _ _) _ _ _ _ _ _) _ _ _ _ _ _

/-! Iterations. -/

/-- Iterations of two steps keep a relation that each step keeps. -/
theorem repeat_rel {α β : Type} (R : α → β → Prop) {f : α → α} {g : β → β}
    (h : ∀ x y, R x y → R (f x) (g y)) (n : ℕ) {x : α} {y : β} (hxy : R x y) :
    R (Nat.repeat f n x) (Nat.repeat g n y) :=
  Nat.rec hxy (fun _ ih ↦ h _ _ ih) n

/-- A left fold over a range whose step ignores the element is an iteration. -/
theorem foldl_range {α : Type} (f : α → α) (n : ℕ) (x : α) :
    (List.range n).foldl (fun p _ ↦ f p) x = Nat.repeat f n x :=
  Nat.rec rfl (fun n ih ↦ by
    rw [List.range_succ, List.foldl_append, ih]
    rfl) n

/-! The compression function. -/

/-- The mirror's eight positions. -/
@[simp] theorem range8_eq : «Blake3.range8» = (List.range 8).map leaf := rfl

/-- The mirror's initialization vector. -/
@[simp] theorem iv_eq : «Blake3.iv» = Ws Blake3.iv := rfl

/-- The mirror's permutation of the message words. -/
theorem msgPermutation_eq : «Blake3.msgPermutation» = Blake3.msgPermutation.map leaf := rfl

/-- The mirror's elements of words' leaves at positions are the leaves of the words there. -/
theorem pick_W (ws : List UInt32) (is : List ℕ) :
    «Blake3.pick» (Ws ws) (is.map leaf) = Ws (is.map (Blake3.wordAt ws)) := by
  simp only [pick_eq, Ws, List.map_map]
  refine List.map_congr_left fun i _ ↦ ?_
  rw [← at_eq, at_W]
  rfl

/-- The mirror's permutation of a block of words' leaves. -/
@[simp] theorem permute_W (m : List UInt32) :
    «Blake3.pick» (Ws m) «Blake3.msgPermutation» = Ws (Blake3.permute m) := by
  rw [msgPermutation_eq, pick_W]
  rfl

/-- The step of the mirror's rounds: a round, and the message words permuted. -/
def roundStep (p : List Tree × List Tree) : List Tree × List Tree :=
  («Blake3.round» p.1 p.2, «Blake3.pick» p.2 «Blake3.msgPermutation»)

/-- The step of the host binding's rounds. -/
def roundStepL (p : List UInt32 × List UInt32) : List UInt32 × List UInt32 :=
  (Blake3.round p.1 p.2, Blake3.permute p.2)

/-- The state after the mirror's step of the rounds. -/
theorem roundStep_fst (p : List Tree × List Tree) : (roundStep p).1 = «Blake3.round» p.1 p.2 := by
  simp only [roundStep]

/-- The message words after the mirror's step of the rounds. -/
theorem roundStep_snd (p : List Tree × List Tree) :
    (roundStep p).2 = «Blake3.pick» p.2 «Blake3.msgPermutation» := by
  simp only [roundStep]

/-- The state after the host binding's step of the rounds. -/
theorem roundStepL_fst (p : List UInt32 × List UInt32) :
    (roundStepL p).1 = Blake3.round p.1 p.2 := by
  simp only [roundStepL]

/-- The message words after the host binding's step of the rounds. -/
theorem roundStepL_snd (p : List UInt32 × List UInt32) :
    (roundStepL p).2 = Blake3.permute p.2 := by
  simp only [roundStepL]

/-- The mirror's compression function is the host binding's. -/
theorem compress_eq (cv m : List UInt32) (counter len : ℕ) (flags : UInt32) :
    «Blake3.compress» (Ws cv) (Ws m) (leaf counter) (leaf len) (W flags) =
      Ws (Blake3.compress cv m counter len flags) := by
  have hiv : «Blake3.pick» «Blake3.iv» (Const.children (mk 0 [leaf 0, leaf 1, leaf 2, leaf 3])) =
      Ws (Blake3.iv.take 4) := rfl
  have hfold : (List.range 7).foldl (fun p (_ : ℕ) ↦ (Blake3.round p.1 p.2, Blake3.permute p.2))
      (cv ++ Blake3.iv.take 4 ++
        [(counter % 2 ^ 32).toUInt32, (counter / 2 ^ 32).toUInt32, len.toUInt32, flags], m) =
      Nat.repeat roundStepL 7 (cv ++ Blake3.iv.take 4 ++
        [(counter % 2 ^ 32).toUInt32, (counter / 2 ^ 32).toUInt32, len.toUInt32, flags], m) :=
    foldl_range roundStepL 7 _
  simp only [«Blake3.compress», Blake3.compress, hiv, hfold, append_eq, single_eq]
  have h0 : RL (Ws cv ++ (Ws (Blake3.iv.take 4) ++ [Const.mod (leaf counter) (leaf 4294967296),
      Const.div (leaf counter) (leaf 4294967296), leaf len, W flags]))
      (cv ++ Blake3.iv.take 4 ++
        [(counter % 2 ^ 32).toUInt32, (counter / 2 ^ 32).toUInt32, len.toUInt32, flags]) := by
    rw [List.append_assoc]
    exact rl_append (rl_Ws cv) (rl_append (rl_Ws _) (rl_cons (rw_nat _) (rl_cons (rw_nat _)
      (rl_cons (rw_nat _) (rl_cons (rw_W _) ⟨rfl, fun i ↦ by
        simpa [List.getD_eq_getElem?_getD] using rw_zero⟩)))))
  have hrep : RL (Nat.repeat roundStep 7 (Ws cv ++ (Ws (Blake3.iv.take 4) ++
      [Const.mod (leaf counter) (leaf 4294967296), Const.div (leaf counter) (leaf 4294967296),
        leaf len, W flags]), Ws m)).1
      (Nat.repeat roundStepL 7 (cv ++ Blake3.iv.take 4 ++
        [(counter % 2 ^ 32).toUInt32, (counter / 2 ^ 32).toUInt32, len.toUInt32, flags], m)).1 :=
    (repeat_rel (fun x y ↦ RL x.1 y.1 ∧ x.2 = Ws y.2) (f := roundStep) (g := roundStepL)
      (fun x y ⟨h, he⟩ ↦ ⟨by
        rw [roundStep_fst, roundStepL_fst, he]
        exact round_rel h y.2, by
        rw [roundStep_snd, roundStepL_snd, he, permute_W]⟩) 7 ⟨h0, rfl⟩).1
  have hM : ∀ X, Const.iter (fun x5 : List Tree × List Tree ↦
      («Blake3.round» x5.1 x5.2, «Blake3.pick» x5.2 «Blake3.msgPermutation»)) X (leaf 7) =
      Nat.repeat roundStep 7 X := fun _ ↦ rfl
  rw [hM]
  generalize Nat.repeat roundStep 7 _ = P at hrep ⊢
  generalize Nat.repeat roundStepL 7 _ = Q at hrep ⊢
  simp only [Const.foldr, List.foldr_cons_eq_append, List.append_nil, List.map_map, Ws,
    List.map_append, range8_eq]
  congr 1
  · refine List.map_congr_left fun i _ ↦ ?_
    change «Blake3.xor» («Prelude.at» P.1 (leaf i)) («Prelude.at» P.1 (leaf (i + 8))) = _
    rw [at_eq, at_eq]
    exact xor_rw (hrep.2 i) (hrep.2 (i + 8))
  · refine List.map_congr_left fun i _ ↦ ?_
    change «Blake3.xor» («Prelude.at» P.1 (leaf (i + 8))) («Prelude.at» (Ws cv) (leaf i)) = _
    rw [at_eq, at_W]
    exact xor_rw (hrep.2 (i + 8)) (rw_W _)

/-- The host binding's compression function gives sixteen words. -/
theorem length_compress (cv m : List UInt32) (counter len : ℕ) (flags : UInt32) :
    (Blake3.compress cv m counter len flags).length = 16 := by
  simp [Blake3.compress]

/-- The mirror's first eight words of words' leaves. -/
theorem take8_W (ws : List UInt32) (h : 8 ≤ ws.length) :
    «Blake3.take8» (Ws ws) = Ws (ws.take 8) := by
  change «Blake3.pick» (Ws ws) «Blake3.range8» = _
  rw [range8_eq, pick_W]
  congr 1
  refine List.ext_getElem (by simp [Nat.min_eq_left h]) fun i h₁ _ ↦ ?_
  have hi : i < ws.length := Nat.lt_of_lt_of_le (by simpa using h₁) h
  simp [Blake3.wordAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-! Compressions not yet made. -/

/-- A compression not yet made, as the mirror's tuple of its chaining value, its block's words,
its counter, its block's length and its flags. -/
def Oe (o : Blake3.Output) : List Tree × List Tree × Tree × Tree × Tree :=
  (Ws o.cv, Ws o.block, leaf o.counter, leaf o.len, W o.flags)

/-- The mirror's chaining value of a compression not yet made. -/
@[simp] theorem chainingValue_eq (o : Blake3.Output) :
    «Blake3.chainingValue» (Oe o) = Ws o.chainingValue := by
  change «Blake3.take8» («Blake3.compress» (Ws o.cv) (Ws o.block) (leaf o.counter) (leaf o.len)
    (W o.flags)) = _
  rw [compress_eq, take8_W _ (by rw [length_compress]; decide)]
  rfl

/-- The mirror's compression of a parent node over two chaining values. -/
@[simp] theorem parentOutput_eq (l r : List UInt32) :
    «Blake3.parentOutput» (Ws l) (Ws r) = Oe (Blake3.parentOutput l r) := by
  simp only [«Blake3.parentOutput», iv_eq, append_eq, Oe, Blake3.parentOutput, Ws, List.map_append]
  rfl

/-! Bytes. -/

/-- A byte as the leaf of its value. -/
def Bt (b : UInt8) : Tree := leaf b.toNat

/-- Bytes as the leaves of their values. -/
abbrev Bs (bs : List UInt8) : List Tree := bs.map Bt

/-- The mirror's element of bytes' leaves at a position. -/
@[simp] theorem at_Bt (bs : List UInt8) (i : ℕ) :
    «Prelude.at» (Bs bs) (leaf i) = Bt (bs.getD i 0) :=
  at_map Bt 0 rfl bs i

/-- The sum of two labels' leaves. -/
@[simp] theorem add_leaf (a b : ℕ) : Const.add (leaf a) (leaf b) = leaf (a + b) := rfl

/-- The product of two labels' leaves. -/
@[simp] theorem mul_leaf (a b : ℕ) : Const.mul (leaf a) (leaf b) = leaf (a * b) := rfl

/-- The children of a node. -/
@[simp] theorem children_mk (l : ℕ) (cs : List Tree) : Const.children (mk l cs) = cs :=
  RoseTree.children_node l cs

/-- A byte raised by a number of bits at most 24 is below {lit}`2^32`. -/
theorem byte_shift_lt (a k : ℕ) (ha : a < 2 ^ 8) (hk : k ≤ 24) : a * 2 ^ k < 2 ^ 32 :=
  calc a * 2 ^ k < 2 ^ 8 * 2 ^ k := Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos k)
    _ ≤ 2 ^ 8 * 2 ^ 24 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)
    _ = 2 ^ 32 := by rw [← Nat.pow_add]

/-- The disjunction of a number below {lit}`2^k` with a multiple of {lit}`2^k` is their sum. -/
theorem or_mul_two_pow (x a k : ℕ) (hx : x < 2 ^ k) : x ||| a * 2 ^ k = a * 2 ^ k + x := by
  rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hx]

/-- A word assembled from four bytes, least significant first. -/
theorem toNat_word (f : ℕ → UInt8) :
    ((List.range 4).foldl (fun (w : UInt32) j ↦ w ||| (f j).toUInt32 <<< (8 * j).toUInt32)
      0).toNat = (f 0).toNat + 256 * ((f 1).toNat + 256 * ((f 2).toNat + 256 * (f 3).toNat)) := by
  change ((((0 ||| (f 0).toUInt32 <<< (0 : UInt32)) ||| (f 1).toUInt32 <<< (8 : UInt32)) |||
    (f 2).toUInt32 <<< (16 : UInt32)) ||| (f 3).toUInt32 <<< (24 : UInt32)).toNat = _
  have h0 := (f 0).toNat_lt
  have h1 := (f 1).toNat_lt
  have h2 := (f 2).toNat_lt
  have h3 := (f 3).toNat_lt
  have s8 : (8 : UInt32).toNat % 32 = 8 := by decide
  have s16 : (16 : UInt32).toNat % 32 = 16 := by decide
  have s24 : (24 : UInt32).toNat % 32 = 24 := by decide
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt32.toNat_zero,
    Nat.zero_or, s8, s16, s24, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (byte_shift_lt _ 0 h0 (by decide)),
    Nat.mod_eq_of_lt (byte_shift_lt _ 8 h1 (by decide)),
    Nat.mod_eq_of_lt (byte_shift_lt _ 16 h2 (by decide)),
    Nat.mod_eq_of_lt (byte_shift_lt _ 24 h3 (by decide))]
  simp only [Nat.reducePow] at h0 h1 h2 h3
  rw [or_mul_two_pow _ _ 8 (by simp only [Nat.reducePow]; omega),
    or_mul_two_pow _ _ 16 (by simp only [Nat.reducePow]; omega),
    or_mul_two_pow _ _ 24 (by simp only [Nat.reducePow]; omega)]
  simp only [Nat.reducePow]
  omega

/-- The mirror's sixteen positions. -/
theorem range16_eq : «Blake3.range16» = (List.range 16).map leaf := rfl

/-- The mirror's little-endian words of a block of bytes' leaves. -/
@[simp] theorem words_eq (block : List UInt8) :
    «Blake3.words» (Bs block) = Ws (Blake3.words block) := by
  simp only [«Blake3.words», Blake3.words, Const.foldr, range16_eq, List.foldr_cons_eq_append,
    List.append_nil, List.map_map, Ws]
  refine List.map_congr_left fun i _ ↦ ?_
  have hw := toNat_word (fun j ↦ block.getD (4 * i + j) 0)
  simp only [Function.comp, W, hw, children_mk, List.foldr_cons, List.foldr_nil, add_leaf,
    mul_leaf, at_Bt, Bt]
  congr 1
  omega

/-- The mirror's reversal of a list, onto an accumulator. -/
theorem foldr_reverse (xs : List Tree) : ∀ acc : List Tree,
    xs.foldr (fun x (k : List Tree → List Tree) acc ↦ k (x :: acc)) (fun acc ↦ acc) acc =
      xs.reverse ++ acc :=
  xs.rec (fun _ ↦ rfl) fun x xs ih acc ↦ by
    rw [List.foldr_cons, ih, List.reverse_cons, List.append_assoc]
    rfl

/-- The mirror's reversal of a list. -/
@[simp] theorem reverse_eq (xs : List Tree) : «Prelude.reverse» xs = xs.reverse := by
  change xs.foldr (fun x (k : List Tree → List Tree) acc ↦ k (x :: acc)) (fun acc ↦ acc) [] = _
  rw [foldr_reverse, List.append_nil]

/-- The mirror's four little-endian bytes of a word's leaf. -/
theorem digits_W (w : UInt32) :
    «Prelude.digitsLsb» (leaf 256) (W w) (leaf 4) =
      Bs ((List.range 4).map fun j ↦ (w >>> (8 * j).toUInt32).toUInt8) := by
  have e : «Prelude.digitsLsb» (leaf 256) (W w) (leaf 4) =
      [leaf (w.toNat % 256), leaf (w.toNat / 256 % 256), leaf (w.toNat / 256 / 256 % 256),
        leaf (w.toNat / 256 / 256 / 256 % 256)] := by
    simp only [«Prelude.digitsLsb», reverse_eq]
    rfl
  have s8 : (8 : UInt32).toNat % 32 = 8 := by decide
  have s16 : (16 : UInt32).toNat % 32 = 16 := by decide
  have s24 : (24 : UInt32).toNat % 32 = 24 := by decide
  rw [e]
  change _ = [Bt (w >>> (0 : UInt32)).toUInt8, Bt (w >>> (8 : UInt32)).toUInt8,
    Bt (w >>> (16 : UInt32)).toUInt8, Bt (w >>> (24 : UInt32)).toUInt8]
  simp only [Bt, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, s8, s16, s24,
    Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, UInt32.toNat_zero, Nat.zero_mod,
    Nat.pow_zero, Nat.div_one, Nat.reducePow, Nat.reduceMul]

/-- The mirror's little-endian bytes of words' leaves. -/
@[simp] theorem bytesOfWords_eq (ws : List UInt32) :
    «Blake3.bytesOfWords» (Ws ws) = Bs (Blake3.bytesOf ws) :=
  ws.rec rfl fun w ws ih ↦ by
    change «Prelude.append» («Prelude.digitsLsb» (leaf 256) (W w) (leaf 4))
      («Blake3.bytesOfWords» (Ws ws)) = _
    rw [ih, append_eq, digits_W]
    simp only [Blake3.bytesOf, List.flatMap_cons, List.map_append]

/-! Pieces of a list. -/

/-- A list's consecutive pieces of a size, at least one, the last possibly shorter or empty: the
host binding's division of bytes into blocks and chunks, at any type of elements. -/
def chunks {α : Type} (n : ℕ) (xs : List α) : List (List α) :=
  (List.range (max 1 ((xs.length + n - 1) / n))).map fun i ↦ (xs.drop (n * i)).take n

/-- A list's consecutive pieces of a size, none of them empty. -/
def chunkList {α : Type} (n : ℕ) (xs : List α) : List (List α) :=
  (List.range ((xs.length + n - 1) / n)).map fun i ↦ (xs.drop (n * i)).take n

/-- The host binding's pieces are the pieces. -/
theorem pieces_chunks (n : ℕ) (bs : List UInt8) : Blake3.pieces n bs = chunks n bs := rfl

/-- The pieces of the image of a list. -/
theorem chunks_map {α β : Type} (f : α → β) (n : ℕ) (xs : List α) :
    chunks n (xs.map f) = (chunks n xs).map (List.map f) := by
  simp only [chunks, List.length_map, List.map_map]
  refine List.map_congr_left fun i _ ↦ ?_
  simp [List.map_drop, List.map_take]

/-- The empty list has no nonempty pieces. -/
theorem chunkList_nil {α : Type} (n : ℕ) (hn : 0 < n) : chunkList n ([] : List α) = [] := by
  simp only [chunkList, List.length_nil, Nat.zero_add, Nat.div_eq_of_lt (Nat.sub_lt hn Nat.one_pos),
    List.range_zero, List.map_nil]

/-- The nonempty pieces of a nonempty list: its first piece, and those of the rest. -/
theorem chunkList_cons {α : Type} (n : ℕ) (hn : 0 < n) (xs : List α) (hxs : xs ≠ []) :
    chunkList n xs = xs.take n :: chunkList n (xs.drop n) := by
  have hL : 0 < xs.length := List.length_pos_iff.mpr hxs
  have hk : (xs.length + n - 1) / n = ((xs.drop n).length + n - 1) / n + 1 := by
    rw [List.length_drop]
    by_cases h : n ≤ xs.length
    · have e : xs.length + n - 1 = xs.length - n + n - 1 + n := by omega
      rw [e, Nat.add_div_right _ hn]
    · have e : xs.length - n + n - 1 = n - 1 := by omega
      rw [e, Nat.div_eq_of_lt (Nat.sub_lt hn Nat.one_pos)]
      exact Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)
  simp only [chunkList, hk, List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg₂ List.cons (by simp) (List.map_congr_left fun i _ ↦ ?_)
  simp only [Function.comp, List.drop_drop, Nat.mul_succ, Nat.add_comm]

/-- The pieces of a list, from its nonempty pieces. -/
theorem chunks_eq {α : Type} (n : ℕ) (hn : 0 < n) (xs : List α) :
    chunks n xs = if xs = [] then [[]] else chunkList n xs := by
  split
  · next h =>
    subst h
    simp only [chunks, List.length_nil, Nat.zero_add,
      Nat.div_eq_of_lt (Nat.sub_lt hn Nat.one_pos), Nat.max_def]
    simp
  · next h =>
    have hk : 1 ≤ (xs.length + n - 1) / n := by
      rw [Nat.le_div_iff_mul_le hn]
      have := List.length_pos_iff.mpr h
      omega
    simp only [chunks, chunkList, Nat.max_eq_right hk]

/-- The step of the mirror's pieces: the element's position counted down from the end, put in
the current piece, which is closed at a position divisible by the size. -/
def pieceStep (n : Tree) (b : Tree) (s : Tree × List Tree × List Tree) :
    Tree × List Tree × List Tree :=
  let k := Const.sub s.1 (leaf 1)
  let cur := b :: s.2.1
  if (Const.eq (Const.mod k n) (leaf 0)).label ≠ 0 then (k, [], Const.node (leaf 0) cur :: s.2.2)
  else (k, cur, s.2.2)

/-- The mirror's pieces over elements at positions none divisible by the size: each put in the
current piece. -/
theorem foldr_pieceStep_open (n : ℕ) (u : List Tree) : ∀ (p : ℕ) (cur D : List Tree),
    (∀ j < u.length, (p + j + 1) % n ≠ 0) →
      u.foldr (pieceStep (leaf n)) (leaf (p + 1 + u.length), cur, D) =
        (leaf (p + 1), u ++ cur, D) :=
  u.rec (fun _ _ _ _ ↦ rfl) fun x u ih p cur D h ↦ by
    rw [List.foldr_cons, List.length_cons, show p + 1 + (u.length + 1) = p + 1 + 1 + u.length by
      omega, ih (p + 1) cur D fun j hj ↦ by
        have := h (j + 1) (by simp; omega)
        rwa [show p + (j + 1) + 1 = p + 1 + j + 1 by omega] at this]
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero] at h0
    simp [pieceStep, Const.sub, Const.mod, Const.eq, ofBool, h0]

/-- The mirror's pieces over a nonempty piece of at most the size, starting at a position
divisible by it: the piece closed. -/
theorem foldr_pieceStep_piece (n : ℕ) (t : List Tree) (ht : t ≠ [])
    (htn : t.length ≤ n) (m : ℕ) (hm : m % n = 0) (D : List Tree) :
    t.foldr (pieceStep (leaf n)) (leaf (m + t.length), [], D) =
      (leaf m, [], Const.node (leaf 0) t :: D) := by
  obtain ⟨x, u, rfl⟩ := List.exists_cons_of_ne_nil ht
  rw [List.foldr_cons, List.length_cons, show m + (u.length + 1) = m + 1 + u.length by omega,
    foldr_pieceStep_open n u m [] D fun j hj ↦ by
      have hj' : j + 1 < n := by simp at htn; omega
      rw [Nat.add_assoc, Nat.add_mod, hm, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj']
      omega]
  simp [pieceStep, Const.sub, Const.mod, Const.eq, ofBool, hm]

/-- The mirror's pieces over a list starting at a position divisible by the size: its nonempty
pieces closed. -/
theorem foldr_pieceStep (n : ℕ) (hn : 0 < n) (c : ℕ) : ∀ (xs : List Tree) (m : ℕ) (D : List Tree),
    m % n = 0 → xs.length ≤ n * c →
      xs.foldr (pieceStep (leaf n)) (leaf (m + xs.length), [], D) =
        (leaf m, [], (chunkList n xs).map (Const.node (leaf 0)) ++ D) :=
  Nat.rec (fun xs m D _ hc ↦ by
      rw [Nat.mul_zero, Nat.le_zero, List.length_eq_zero_iff] at hc
      subst hc
      rw [chunkList_nil n hn]
      rfl)
    (fun c ih xs m D hm hc ↦ by
      by_cases hxs : xs = []
      · subst hxs
        rw [chunkList_nil n hn]
        rfl
      rw [chunkList_cons n hn xs hxs, List.map_cons, List.cons_append]
      have hB : (xs.drop n).foldr (pieceStep (leaf n)) (leaf (m + xs.length), [], D) =
          (leaf (m + (xs.take n).length), [],
            (chunkList n (xs.drop n)).map (Const.node (leaf 0)) ++ D) := by
        by_cases h : n ≤ xs.length
        · have e : m + xs.length = m + n + (xs.drop n).length := by
            rw [List.length_drop]; omega
          rw [e, ih (xs.drop n) (m + n) D (by rw [Nat.add_mod_right, hm])
            (by rw [List.length_drop, Nat.mul_succ] at *; omega), List.length_take,
            Nat.min_eq_left h]
        · rw [List.drop_eq_nil_of_le (by omega), chunkList_nil n hn, List.length_take,
            Nat.min_eq_right (by omega)]
          rfl
      rw [← congrArg (List.foldr (pieceStep (leaf n)) (leaf (m + xs.length), [], D))
        (List.take_append_drop n xs), List.foldr_append, hB]
      exact foldr_pieceStep_piece n (xs.take n) (by simp [hxs, Nat.pos_iff_ne_zero.mp hn])
        (by simp) m hm _) c

/-- The mirror's pieces of a list are the host binding's, each a node over its elements. -/
theorem pieces_eq (n : ℕ) (hn : 0 < n) (xs : List Tree) :
    «Blake3.pieces» (leaf n) xs = (chunks n xs).map (Const.node (leaf 0)) := by
  change Const.lcase (xs.foldr (pieceStep (leaf n)) («Prelude.length» xs, [], [])).2.2
    («Prelude.single» (Const.node (leaf 0) [])) (fun x3 x4 ↦ x3 :: x4) = _
  have h := foldr_pieceStep n hn xs.length xs 0 [] (Nat.zero_mod n)
    (Nat.le_mul_of_pos_left _ hn)
  rw [Nat.zero_add] at h
  rw [length_eq, h, chunks_eq n hn]
  split
  · next hxs =>
    subst hxs
    rw [chunkList_nil n hn]
    rfl
  · next hxs =>
    rw [chunkList_cons n hn xs hxs, List.append_nil]
    rfl

/-- A list of bytes as a node over their leaves. -/
def Bn (bs : List UInt8) : Tree := RoseTree.node 0 (Bs bs)

/-- The mirror's pieces of bytes' leaves are the nodes over the host binding's pieces. -/
theorem pieces_Bs (n : ℕ) (hn : 0 < n) (bs : List UInt8) :
    «Blake3.pieces» (leaf n) (Bs bs) = (Blake3.pieces n bs).map Bn := by
  rw [pieces_eq n hn, chunks_map, pieces_chunks, List.map_map]
  rfl

/-! Iterations counting their steps. -/

/-- The mirror's iteration from zero whose step reads the element of a list at its count, each
state the leaf of the count beside an encoded state, is the host binding's left fold over the
prefix of the list numbered by position. -/
theorem repeat_zipIdx {β σ : Type} (E : σ → List Tree) (L : List β) (d : β) (F : σ → β × ℕ → σ)
    {g : Tree × List Tree → Tree × List Tree}
    (h : ∀ k s, g (leaf k, E s) = (leaf (k + 1), E (F s (L.getD k d, k)))) (s : σ) (m : ℕ) :
    m ≤ L.length → Nat.repeat g m (leaf 0, E s) = (leaf m, E ((L.take m).zipIdx.foldl F s)) :=
  Nat.rec (fun _ ↦ rfl) (fun m ih hm ↦ by
    have hlt : m < L.length := hm
    rw [Nat.repeat, ih (Nat.le_of_lt hm), h, List.take_add_one, List.getElem?_eq_getElem hlt,
      Option.toList_some, List.zipIdx_append, List.foldl_append, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hm), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
      Option.getD_some]
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add]) m

/-- Iteration by a tree. -/
@[simp] theorem iter_leaf {α : Type} (f : α → α) (z : α) (k : ℕ) :
    Const.iter f z (leaf k) = Nat.repeat f k z := rfl

/-- The difference of two labels' leaves. -/
@[simp] theorem sub_leaf (a b : ℕ) : Const.sub (leaf a) (leaf b) = leaf (a - b) := rfl

/-- The children of a node over bytes' leaves. -/
@[simp] theorem children_Bn (bs : List UInt8) : Const.children (Bn bs) = Bs bs :=
  RoseTree.children_node 0 _

/-- The mirror's element of nodes over bytes' leaves at a position. -/
@[simp] theorem at_Bn (bss : List (List UInt8)) (i : ℕ) :
    «Prelude.at» (bss.map Bn) (leaf i) = Bn (bss.getD i []) :=
  at_map Bn [] rfl bss i

/-- The test of a label's leaf against a number, as a word. -/
theorem if_eq_leaf (k a : ℕ) (x y : UInt32) :
    (if (Const.eq (leaf k) (leaf a)).label ≠ 0 then W x else W y) =
      W (if k == a then x else y) := by
  by_cases h : k = a <;> simp [Const.eq, ofBool, h]

/-! Chunks. -/

/-- The mirror's output of a chunk of bytes' leaves. -/
theorem chunkOutput_eq (counter : ℕ) (chunk : List UInt8) :
    «Blake3.chunkOutput» (leaf counter) (Bs chunk) = Oe (Blake3.chunkOutput counter chunk) := by
  simp only [«Blake3.chunkOutput», Blake3.chunkOutput, pieces_Bs 64 (by decide), length_eq,
    List.length_map, sub_leaf, iter_leaf, iv_eq]
  rw [repeat_zipIdx (E := Ws) (L := Blake3.pieces 64 chunk) (d := [])
    (F := fun cv (b : List UInt8 × ℕ) ↦ (Blake3.compress cv (Blake3.words b.1) counter 64
      (if b.2 == 0 then Blake3.chunkStart else 0)).take 8)]
  · simp only [at_Bn, children_Bn, words_eq, Oe, List.length_map]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
    by_cases h : (Blake3.pieces 64 chunk).length = 1 <;> simp [h, Const.eq, ofBool] <;> rfl
  · intro k s
    simp only [at_Bn, children_Bn, words_eq, add_leaf]
    rw [show (if (Const.eq (leaf k) (leaf 0)).label ≠ 0 then leaf 1 else leaf 0) =
      W (if k == 0 then Blake3.chunkStart else 0) from if_eq_leaf k 0 Blake3.chunkStart 0,
      compress_eq,
      take8_W _ (by rw [length_compress]; decide)]
  · omega

/-! The stack of subtrees' chaining values. -/

/-- A chaining value as a node over its words' leaves. -/
def Sn (cv : List UInt32) : Tree := RoseTree.node 0 (Ws cv)

/-- The children of a node over words' leaves. -/
@[simp] theorem children_Sn (cv : List UInt32) : Const.children (Sn cv) = Ws cv :=
  RoseTree.children_node 0 _

/-- Iterations of two steps, the first at encoded states computing the encoding of the second. -/
theorem repeat_enc {α β : Type} (e : β → α) {g : α → α} {f : β → β} (h : ∀ y, g (e y) = e (f y))
    (n : ℕ) (y : β) : Nat.repeat g n (e y) = e (Nat.repeat f n y) :=
  Nat.rec rfl (fun _ ih ↦ by rw [Nat.repeat, ih, h]; rfl) n

/-- The state of the mirror's merging of subtrees: the stack, the chaining value and the number
of chunks still to merge by. -/
def eP (p : List (List UInt32) × List UInt32 × ℕ) : List Tree × List Tree × Tree :=
  (p.1.map Sn, Ws p.2.1, leaf p.2.2)

/-- The mirror's test whether two completed subtrees are merged: the number of chunks still to
merge by is even and not zero. -/
theorem merge_test (k : ℕ) :
    («Prelude.and» (Const.eq (Const.mod (leaf k) (leaf 2)) (leaf 0))
      (Const.lt (leaf 0) (leaf k))).label ≠ 0 ↔ (k % 2 == 0 && k != 0) = true := by
  by_cases h2 : k % 2 = 0
  · by_cases h0 : k = 0
    · subst h0
      simp [«Prelude.and», Const.eq, Const.mod, Const.lt, ofBool]
    · simp [«Prelude.and», Const.eq, Const.mod, Const.lt, ofBool, h2, h0, Nat.pos_of_ne_zero h0]
  · simp [«Prelude.and», Const.eq, Const.mod, ofBool, h2]

/-- The mirror's chaining value pushed onto a stack of chaining values. -/
theorem push_eq (stack : List (List UInt32)) (cv : List UInt32) (total : ℕ) :
    «Blake3.push» (stack.map Sn) (Ws cv) (leaf total) = (Blake3.push stack cv total).map Sn := by
  simp only [«Blake3.push», Blake3.push, iter_leaf]
  generalize hL : List.foldl _ (stack, cv, total) (List.range 64) = q
  generalize hM : Nat.repeat _ 64 (stack.map Sn, Ws cv, leaf total) = q'
  have hq : q' = eP q := by
    rw [← hL, ← hM, foldl_range]
    refine repeat_enc eP (y := (stack, cv, total)) (fun ⟨st, c, k⟩ ↦ ?_) 64
    dsimp only [eP]
    simp only [merge_test]
    by_cases hb : (k % 2 == 0 && k != 0) = true
    · simp only [hb, ↓reduceIte]
      rcases st with _ | ⟨l, rest⟩
      · rfl
      · simp only [List.map_cons, Const.lcase, children_Sn, parentOutput_eq, chainingValue_eq]
        rfl
    · simp only [hb, ↓reduceIte, Bool.false_eq_true]
  rw [hq]
  rfl

/-! The hash. -/

/-- The mirror's merging of the stack of chaining values into the output of the root. -/
theorem foldr_parents (stack : List (List UInt32)) : ∀ o : Blake3.Output,
    (stack.map Sn).foldr (fun l (k : _ → List Tree × List Tree × Tree × Tree × Tree) o ↦
      k («Blake3.parentOutput» (Const.children l) («Blake3.chainingValue» o))) (fun o ↦ o) (Oe o) =
      Oe (stack.foldl (fun o l ↦ Blake3.parentOutput l o.chainingValue) o) :=
  stack.rec (fun _ ↦ rfl) fun l stack ih o ↦ by
    rw [List.map_cons, List.foldr_cons, List.foldl_cons, ← ih]
    simp only [children_Sn, chainingValue_eq, parentOutput_eq]

/-- The flags of a chunk's output are below eight. -/
theorem flags_chunkOutput (counter : ℕ) (chunk : List UInt8) :
    (Blake3.chunkOutput counter chunk).flags.toNat < 8 := by
  simp only [Blake3.chunkOutput]
  split <;> decide

/-- The flags of the output the stack merges into are below eight. -/
theorem flags_parents (stack : List (List UInt32)) : ∀ o : Blake3.Output, o.flags.toNat < 8 →
    (stack.foldl (fun o l ↦ Blake3.parentOutput l o.chainingValue) o).flags.toNat < 8 :=
  stack.rec (fun _ h ↦ h) fun _ _ ih _ _ ↦ ih _ (show Blake3.parent.toNat < 8 by decide)

/-- The flags below eight with the root's flag. -/
theorem toNat_or_root (f : UInt32) (h : f.toNat < 8) : (f ||| Blake3.root).toNat = f.toNat + 8 := by
  rw [UInt32.toNat_or, show Blake3.root.toNat = 1 * 2 ^ 3 from rfl,
    or_mul_two_pow _ _ _ h, Nat.add_comm]
  rfl

/-- The hash written in Geb agrees with the host binding at every list of bytes. -/
theorem blake3_agrees : Blake3.Accelerate.Agrees «Blake3.blake3» := fun bs ↦ by
  change «Blake3.blake3» (Bs bs) = Bs (Blake3.hash bs)
  simp only [«Blake3.blake3», Blake3.hash, pieces_Bs 1024 (by decide), length_eq,
    List.length_map, sub_leaf, iter_leaf]
  rw [show ((leaf 0, []) : Tree × List Tree) = (leaf 0, ([] : List (List UInt32)).map Sn) from rfl,
    repeat_zipIdx (E := List.map Sn) (L := Blake3.pieces 1024 bs) (d := [])
    (F := fun st (c : List UInt8 × ℕ) ↦
      Blake3.push st (Blake3.chunkOutput c.2 c.1).chainingValue (c.2 + 1)) (s := [])]
  · simp only [at_Bn, children_Bn, chunkOutput_eq, Const.foldr]
    rw [foldr_parents]
    have hf := flags_parents (List.foldl (fun st (c : List UInt8 × ℕ) ↦
      Blake3.push st (Blake3.chunkOutput c.2 c.1).chainingValue (c.2 + 1)) []
        ((Blake3.pieces 1024 bs).take ((Blake3.pieces 1024 bs).length - 1)).zipIdx)
      _ (flags_chunkOutput ((Blake3.pieces 1024 bs).length - 1)
        ((Blake3.pieces 1024 bs).getD ((Blake3.pieces 1024 bs).length - 1) []))
    generalize List.foldl (fun o l ↦ Blake3.parentOutput l o.chainingValue) _ _ = o at hf ⊢
    have hroot : Const.add (W o.flags) (leaf 8) = W (o.flags ||| Blake3.root) := by
      rw [W, add_leaf, W, toNat_or_root _ hf]
    simp only [Oe, hroot, compress_eq]
    rw [take8_W _ (by rw [length_compress]; decide), bytesOfWords_eq]
  · intro k s
    simp only [add_leaf, at_Bn, children_Bn, chunkOutput_eq, chainingValue_eq, push_eq]
  · omega

/-- The function the Lean the compiler emits binds to the hash written in Geb, the host binding
at the leaves of bytes, is the mirror's hash: compiled code that runs it computes what the hash
written in Geb computes, at every argument. -/
theorem blake3_accel : «Blake3.blake3$accel» = «Blake3.blake3» :=
  Blake3.Accelerate.hashRun_eq blake3_agrees

/-- The function bound to the hash written in Geb where the two are to be compared
({name}`Geb.Blake3.Accelerate.hashRunShadow`) is the mirror's hash as well. -/
theorem blake3_shadow : Blake3.Accelerate.hashRunShadow «Blake3.blake3» = «Blake3.blake3» :=
  Blake3.Accelerate.hashRunShadow_eq blake3_agrees

/-- The input of the official test vectors of a length. -/
def input (n : ℕ) : List UInt8 := (List.range n).map fun i ↦ (i % 251).toUInt8

-- the hash written in Geb, the function bound to it and the function that runs both compute the
-- host binding's digest about the block, chunk and tree boundaries
#guard [0, 1, 64, 65, 1024, 1025, 2049].all fun n ↦
  let x := Blake3.Accelerate.encBytes (input n)
  let e := Blake3.Accelerate.encBytes (Blake3.hash (input n))
  «Blake3.blake3$geb» x == e && «Blake3.blake3$accel» x == e &&
    Blake3.Accelerate.hashRunShadow «Blake3.blake3$geb» x == e
-- it reads the leaves of bytes as those bytes, so that the host binding runs
#guard (Blake3.Accelerate.decBytes (Blake3.Accelerate.encBytes (input 65))).isSome
-- and at a list that represents no bytes it takes the value of the hash written in Geb
#guard (Blake3.Accelerate.decBytes [leaf 256]).isNone
#guard (Blake3.Accelerate.decBytes [RoseTree.node 7 [leaf 0]]).isNone
#guard «Blake3.blake3$accel» [leaf 256, RoseTree.node 7 [leaf 0]] ==
  «Blake3.blake3$geb» [leaf 256, RoseTree.node 7 [leaf 0]]

end GebTests.Prototypes.Kernel.Blake3Mirror

end
