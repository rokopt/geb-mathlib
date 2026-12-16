/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import Geb.Prototypes.RoseTree.PackedDecode

set_option doc.verso true

/-!
# The reader by words

The reader {name}`Geb.Packed.run` passes over a buffer a word at a time, by
{name}`Geb.Packed.stepWord`, which consumes a whole word of payload in one step and otherwise
steps through the word's bits. This module proves that the reader by words reaches the state
the reader by bits reaches on the buffer's bits, and with the reader by bits of the module
{lit}`Geb.Prototypes.RoseTree.PackedDecode`, that the decoder retracts the serialization.

## Main definitions

* {lit}`Inv` — the invariant of the reader's states under which a payload word may be consumed
  in one step: a payload has bits left and a value below its weight.
* {lit}`bitLoop`, {lit}`rawLoop`, {lit}`wordsLoop` — the loops of the reader by words, as
  functions of their iteration count.

## Main statements

* {lit}`stepWord_eq` — a step by a word is the steps by its bits.
* {lit}`run_eq` — the reader by words is the reader by bits over the buffer's bits.
* {lit}`decode_encode` — the decoder retracts the serialization.
* {lit}`nbits_encode`, {lit}`labelsFit_of_length` — the serialization's bit count, and the
  bound on labels that a bit count below {lit}`2 ^ 64` implies.

## Tags

serialization, decoder, machine word, retraction
-/

@[expose] public section

namespace Geb.Packed

/-- A state whose payload, if it is passing over one, has bits left and a value below its
weight: every state the reader reaches from {name}`St.init`. -/
def Inv (st : St) : Prop :=
  ∀ rem taken acc, st.mode = .payload rem taken acc → 0 < rem ∧ acc < 2 ^ taken

theorem finishNode_mode (st : St) (l : ℕ) :
    (finishNode st l).mode = .arity 0 ∨ (finishNode st l).mode = .done ∨
      (finishNode st l).mode = .fail := by
  unfold finishNode
  split_ifs
  · split <;> simp
  · simp

theorem inv_finishNode (st : St) (l : ℕ) : Inv (finishNode st l) := by
  intro rem taken acc h
  rcases finishNode_mode st l with h' | h' | h' <;> rw [h'] at h <;> cases h

theorem inv_settle_payload (rem taken acc p S ar r) (h : acc < 2 ^ taken) :
    Inv (settle ⟨.payload rem taken acc, p, S, ar, r⟩) := by
  rcases rem with _ | rem
  · rw [settle_payload_zero]; exact inv_finishNode _ _
  · rw [settle_payload_succ]
    intro rem' taken' acc' h'
    cases h'
    exact ⟨Nat.succ_pos _, h⟩

theorem inv_settle_len (rem acc top p S ar r) : Inv (settle ⟨.len rem acc top, p, S, ar, r⟩) := by
  rcases rem with _ | rem
  · rw [settle_len_zero]; exact inv_settle_payload _ _ _ _ _ _ _ (by decide)
  · rw [settle_len_succ]
    intro _ _ _ h'
    cases h'

theorem inv_settle_size (rem acc top p S ar r) :
    Inv (settle ⟨.size rem acc top, p, S, ar, r⟩) := by
  rcases rem with _ | rem
  · rw [settle_size_zero]; exact inv_settle_len _ _ _ _ _ _ _
  · rw [settle_size_succ]
    intro _ _ _ h'
    cases h'

theorem inv_stepBit (st : St) (h : Inv st) (b : Bool) : Inv (stepBit st b) := by
  obtain ⟨m, p, S, ar, r⟩ := st
  cases m with
  | arity k =>
    cases b
    · by_cases hp : p = 0
      · simp only [stepBit, hp, ↓reduceIte, Bool.false_eq_true]
        intro _ _ _ h'; cases h'
      · simp only [stepBit, hp, ↓reduceIte, Bool.false_eq_true]
        intro _ _ _ h'; cases h'
    · intro _ _ _ h'; cases h'
  | zeros z =>
    cases b
    · intro _ _ _ h'; cases h'
    · exact inv_settle_size _ _ _ _ _ _ _
  | size rem acc top => exact inv_settle_size _ _ _ _ _ _ _
  | len rem acc top => exact inv_settle_len _ _ _ _ _ _ _
  | payload rem taken acc =>
    have hacc := (h rem taken acc rfl).2
    refine inv_settle_payload _ _ _ _ _ _ _ ?_
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hacc, Nat.shiftLeft_eq, pow_succ]
    have := Nat.mul_le_mul_right (2 ^ taken) (Bool.toNat_le b)
    rw [Nat.one_mul] at this
    omega
  | done => intro _ _ _ h'; cases h'
  | fail => intro _ _ _ h'; cases h'

theorem inv_foldl (bs : List Bool) : ∀ st, Inv st → Inv (bs.foldl stepBit st) :=
  List.rec (fun _ h ↦ h) (fun b _ ih st h ↦ ih _ (inv_stepBit st h b)) bs

theorem inv_init : Inv St.init := by intro _ _ _ h; cases h

theorem wordBit (w : UInt64) (j : ℕ) (hj : j < 64) :
    (((w >>> j.toUInt64) &&& 1) == 1) = w.toNat.testBit j := by
  rw [Nat.testBit, Bool.eq_iff_iff]
  simp only [beq_iff_eq, bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_and,
    shiftRight_toNat w j hj, UInt64.toNat_one, Nat.and_one_is_mod, Nat.one_and_eq_mod_two,
    Nat.shiftRight_eq_div_pow]
  exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- The bit-by-bit loop of {name}`stepWord`. -/
def bitLoop (w : UInt64) (st : St) (k : ℕ) : St :=
  Nat.fold k (fun j _ st ↦ stepBit st (((w >>> j.toUInt64) &&& 1) == 1)) st

theorem bitLoop_eq (w : UInt64) (st : St) : ∀ k, k ≤ 64 →
    bitLoop w st k = (lowBits w.toNat k).foldl stepBit st := by
  intro k
  refine Nat.rec (fun _ ↦ by simp [bitLoop, lowBits]) (fun k ih hk ↦ ?_) k
  have hs : bitLoop w st (k + 1) = stepBit (bitLoop w st k) (((w >>> k.toUInt64) &&& 1) == 1) :=
    Nat.fold_succ _ _ _
  rw [hs, ih (by omega), wordBit w k (by omega)]
  simp only [lowBits, List.range_succ, List.map_append, List.foldl_append]
  rfl

theorem stepBit_fail (p S ar r) (b : Bool) :
    stepBit ⟨.fail, p, S, ar, r⟩ b = ⟨.fail, p, S, ar, r⟩ := rfl

theorem foldl_fail (p S ar r) (bs : List Bool) :
    bs.foldl stepBit ⟨.fail, p, S, ar, r⟩ = ⟨.fail, p, S, ar, r⟩ :=
  List.rec rfl (fun _ _ ih ↦ ih) bs

theorem payload_prefix (p S ar r) : ∀ j rem taken acc v, j ≤ rem → 0 < rem → acc < 2 ^ taken →
    (lowBits v j).foldl stepBit ⟨.payload rem taken acc, p, S, ar, r⟩ =
      settle ⟨.payload (rem - j) (taken + j) (acc + 2 ^ taken * (v % 2 ^ j)), p, S, ar, r⟩ := by
  intro j
  refine Nat.rec (fun rem taken acc v _ hr _ ↦ ?_) (fun j ih rem taken acc v hj hr hacc ↦ ?_) j
  · obtain ⟨n, rfl⟩ : ∃ n, rem = n + 1 := ⟨rem - 1, by omega⟩
    simp [lowBits, Nat.mod_one, settle_payload_succ]
  · have hor : acc ||| (v.testBit 0).toNat <<< taken = acc + 2 ^ taken * (v % 2) := by
      rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hacc, Nat.shiftLeft_eq, toNat_testBit_zero]
      ring
    have hlt : acc + 2 ^ taken * (v % 2) < 2 ^ (taken + 1) := by
      rw [pow_succ]
      have := Nat.mul_le_mul_left (2 ^ taken)
        (show v % 2 ≤ 1 from Nat.le_of_lt_succ (Nat.mod_lt v Nat.two_pos))
      rw [Nat.mul_one] at this
      omega
    rw [lowBits_succ_cons, List.foldl_cons, show stepBit ⟨.payload rem taken acc, p, S, ar, r⟩
      (v.testBit 0) = settle ⟨.payload (rem - 1) (taken + 1)
        (acc ||| (v.testBit 0).toNat <<< taken), p, S, ar, r⟩ from rfl, hor]
    rcases j with _ | j
    · simp [lowBits]
    · obtain ⟨n, hn⟩ : ∃ n, rem - 1 = n + 1 := ⟨rem - 2, by omega⟩
      rw [hn, settle_payload_succ, ← hn, ih _ _ _ _ (by omega) (by omega) hlt,
        show v % 2 ^ (j + 1 + 1) = v % 2 + 2 * (v / 2 % 2 ^ (j + 1)) by
          rw [pow_succ']; exact mod_mul_of_pos _ _ _ (by decide) (Nat.two_pow_pos _), pow_succ,
        show rem - 1 - (j + 1) = rem - (j + 1 + 1) by omega,
        show taken + 1 + (j + 1) = taken + (j + 1 + 1) by omega]
      congr 3
      ring

theorem stepWord_eq (st : St) (h : Inv st) (w : UInt64) (k : ℕ) (hk : k ≤ 64)
    (hw : w.toNat < 2 ^ k) : stepWord st w k = (lowBits w.toNat k).foldl stepBit st := by
  obtain ⟨m, p, S, ar, r⟩ := st
  cases m with
  | payload rem taken acc =>
    obtain ⟨hr, hacc⟩ := h rem taken acc rfl
    unfold stepWord
    simp only
    split_ifs with hrk
    · rw [payload_prefix _ _ _ _ _ _ _ _ _ hrk hr hacc, Nat.mod_eq_of_lt hw, Nat.or_comm,
        ← Nat.shiftLeft_add_eq_or_of_lt hacc, Nat.shiftLeft_eq]
      congr 3
      ring
    · exact bitLoop_eq w _ k hk
  | fail => exact (foldl_fail _ _ _ _ _).symm
  | arity _ => exact bitLoop_eq w _ k hk
  | zeros _ => exact bitLoop_eq w _ k hk
  | size _ _ _ => exact bitLoop_eq w _ k hk
  | len _ _ _ => exact bitLoop_eq w _ k hk
  | done => exact bitLoop_eq w _ k hk

/-- The byte at a position of a buffer's bytes, zero beyond them. -/
theorem byteAt_eq (bs : ByteArray) (q : ℕ) :
    (if q < bs.size then bs.get! q else 0) = bs.data.toList.getD q 0 := by
  split_ifs with h
  · exact get!_eq_getD _ _
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_toList]; omega)]
    rfl

theorem testBit_byte (l : List UInt8) (q r : ℕ) (hr : r < 8) :
    (l.getD q 0).toNat.testBit r = (valOf l).testBit (8 * q + r) := by
  rw [testBit_valOf]
  congr 3 <;> omega

theorem testBit_shiftLeft_mod (x s t : ℕ) (ht : t < 64) :
    ((x <<< s) % 2 ^ 64).testBit t = (decide (s ≤ t) && x.testBit (t - s)) := by
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  simp [ht]

/-- The loop of {name}`Buf.readBits` that gathers eight bytes into a word. -/
def rawLoop (bs : ByteArray) (first m : ℕ) : UInt64 :=
  Nat.fold m (fun j _ acc ↦
    let byte := if first + j < bs.size then bs.get! (first + j) else 0
    if j = 8 then acc else acc ||| (byte.toUInt64 <<< (8 * j).toUInt64)) 0

theorem testBit_rawLoop (bs : ByteArray) (first : ℕ) : ∀ m, m ≤ 9 → ∀ t, t < 64 →
    (rawLoop bs first m).toNat.testBit t =
      (decide (t / 8 < m) && (valOf bs.data.toList).testBit (8 * first + t)) := by
  intro m
  refine Nat.rec (fun _ t _ ↦ by simp [rawLoop]) (fun m ih hm t ht ↦ ?_) m
  have hs : rawLoop bs first (m + 1) =
      (let byte := if first + m < bs.size then bs.get! (first + m) else 0
       if m = 8 then rawLoop bs first m
       else rawLoop bs first m ||| (byte.toUInt64 <<< (8 * m).toUInt64)) := Nat.fold_succ _ _ _
  rw [hs]
  by_cases h8 : m = 8
  · subst h8
    simp only [↓reduceIte]
    rw [ih (by omega) t ht]
    simp [show t / 8 < 8 by omega, show t / 8 < 9 by omega]
  · simp only [h8, ↓reduceIte]
    rw [UInt64.toNat_or, Nat.testBit_or, ih (by omega) t ht, UInt64.toNat_shiftLeft,
      UInt8.toNat_toUInt64, Nat.toUInt64_eq, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : 8 * m < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * m < 64),
      testBit_shiftLeft_mod _ _ _ ht, byteAt_eq]
    by_cases hlo : 8 * m ≤ t
    · by_cases hhi : t < 8 * m + 8
      · rw [testBit_byte _ _ _ (by omega), show 8 * (first + m) + (t - 8 * m) = 8 * first + t by
          omega]
        simp [hlo, show ¬ t / 8 < m by omega, show t / 8 < m + 1 by omega]
      · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (UInt8.toNat_lt _)
          (Nat.pow_le_pow_right (by decide) (by omega)))]
        simp [show ¬ t / 8 < m by omega, show ¬ t / 8 < m + 1 by omega]
    · simp [hlo, show t / 8 < m by omega, show t / 8 < m + 1 by omega]

theorem testBit_readBits (b : Buf) (i k : ℕ) (hk : k ≤ 64) (t : ℕ) :
    (b.readBits i k).toNat.testBit t =
      (decide (t < k) && (valOf b.bytes.data.toList).testBit (i + t)) := by
  set V := valOf b.bytes.data.toList with hV
  have hraw : ∀ u, u < 64 → (rawLoop b.bytes (i / 8) 9).toNat.testBit u =
      V.testBit (8 * (i / 8) + u) := fun u hu ↦ by
    rw [testBit_rawLoop _ _ 9 le_rfl u hu]; simp [show u / 8 < 9 by omega, hV]
  have hrawlt : (rawLoop b.bytes (i / 8) 9).toNat < 2 ^ 64 := UInt64.toNat_lt _
  have hsh : ((rawLoop b.bytes (i / 8) 9 >>> (i % 8).toUInt64).toNat).testBit t =
      (decide (t + i % 8 < 64) && V.testBit (i + t)) := by
    rw [shiftRight_toNat _ _ (by omega), Nat.testBit_div_two_pow]
    by_cases h : t + i % 8 < 64
    · rw [hraw _ h, show 8 * (i / 8) + (t + i % 8) = i + t by omega]; simp [h]
    · rw [Nat.testBit_eq_false_of_lt (hrawlt.trans_le (Nat.pow_le_pow_right (by decide)
        (by omega)))]
      simp [h]
  unfold Buf.readBits
  simp only
  rw [mask_toNat _ _ hk, Nat.testBit_mod_two_pow]
  by_cases htk : t < k
  · simp only [htk, decide_true, Bool.true_and]
    rw [UInt64.toNat_or, Nat.testBit_or]
    change (((rawLoop b.bytes (i / 8) 9 >>> (i % 8).toUInt64).toNat).testBit t || _) = _
    rw [hsh, byteAt_eq]
    split_ifs with hoff
    · simp [show t + i % 8 < 64 by omega]
    · rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, Nat.toUInt64_eq, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega : 64 - i % 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 64 - i % 8 < 64), testBit_shiftLeft_mod _ _ _ (by omega)]
      by_cases h : t + i % 8 < 64
      · simp [h, show ¬ 64 - i % 8 ≤ t by omega]
      · rw [testBit_byte _ _ _ (by omega),
          show 8 * (i / 8 + 8) + (t - (64 - i % 8)) = i + t by omega]
        simp [h, show 64 - i % 8 ≤ t by omega, hV]
  · simp [htk]

theorem readBits_lt (b : Buf) (i k : ℕ) (hk : k ≤ 64) : (b.readBits i k).toNat < 2 ^ k := by
  unfold Buf.readBits
  simp only
  rw [mask_toNat _ _ hk]
  exact Nat.mod_lt _ (Nat.two_pow_pos k)

theorem lowBits_readBits (b : Buf) (i k : ℕ) (hk : k ≤ 64) :
    lowBits (b.readBits i k).toNat k = lowBits (valOf b.bytes.data.toList / 2 ^ i) k :=
  lowBits_congr _ _ _ fun t ht ↦ by
    rw [testBit_readBits _ _ _ hk, Nat.testBit_div_two_pow, Nat.add_comm t i]
    simp [ht]

/-- The loop of {name}`run` over a buffer's whole words. -/
def wordsLoop (b : Buf) (j : ℕ) : St :=
  Nat.fold j (fun i _ st ↦ stepWord st (b.readBits (64 * i) 64) 64) St.init

theorem wordsLoop_eq (b : Buf) : ∀ j,
    wordsLoop b j = (lowBits (valOf b.bytes.data.toList) (64 * j)).foldl stepBit St.init := by
  intro j
  refine Nat.rec (by simp [wordsLoop, lowBits]) (fun j ih ↦ ?_) j
  have hs : wordsLoop b (j + 1) = stepWord (wordsLoop b j) (b.readBits (64 * j) 64) 64 :=
    Nat.fold_succ _ _ _
  rw [hs, ih, stepWord_eq _ (inv_foldl _ _ inv_init) _ _ le_rfl (readBits_lt _ _ _ le_rfl),
    lowBits_readBits _ _ _ le_rfl, ← List.foldl_append, ← lowBits_append, Nat.mul_succ]

/-- The reader by words is the reader by bits over the buffer's bits. -/
theorem run_eq (b : Buf) : run b = b.toList.foldl stepBit St.init := by
  have hs : run b = stepWord (wordsLoop b (b.nbits / 64)) (b.readBits (64 * (b.nbits / 64))
      (b.nbits % 64)) (b.nbits % 64) := rfl
  rw [hs, wordsLoop_eq, stepWord_eq _ (inv_foldl _ _ inv_init) _ _ (by omega)
    (readBits_lt _ _ _ (by omega)), lowBits_readBits _ _ _ (by omega), ← List.foldl_append,
    ← lowBits_append, Nat.div_add_mod, toList_eq]

/-- The word-level decoder retracts the word-level serialization. -/
theorem decode_encode (t : Geb.RoseTree ℕ) (ht : LabelsFit t) : decode (encode t) = some t := by
  rw [decode, run_eq, (encode_spec t ht).2, foldl_treeBits]

theorem nbits_pushBits (b : Buf) (w : UInt64) (k : ℕ) : (b.pushBits w k).nbits = b.nbits + k :=
  rfl

theorem nbits_onesLoop (b : Buf) : ∀ m, (onesLoop b m).nbits = b.nbits + 64 * m := by
  intro m
  refine Nat.rec (by simp [onesLoop]) (fun m ih ↦ ?_) m
  have hs : onesLoop b (m + 1) = (onesLoop b m).pushBits (0 - 1) 64 := Nat.fold_succ _ _ _
  rw [hs, nbits_pushBits, ih]
  omega

theorem nbits_labelLoop (m : ℕ) (b : Buf) : ∀ i, (labelLoop m b i).nbits = b.nbits + 64 * i := by
  intro i
  refine Nat.rec (by simp [labelLoop]) (fun i ih ↦ ?_) i
  have hs : labelLoop m b (i + 1) = (labelLoop m b i).pushBits (m >>> (64 * i)).toUInt64 64 :=
    Nat.fold_succ _ _ _
  rw [hs, nbits_pushBits, ih]
  omega

theorem nbits_writeNode (b : Buf) (k a : ℕ) :
    (writeNode b k a).nbits = b.nbits + (nodeBits k a).length := by
  have h1 : (b.pushOnes k).nbits = b.nbits + k := by
    rw [show b.pushOnes k = (onesLoop b (k / 64)).pushBits (0 - 1) (k % 64) from rfl,
      nbits_pushBits, nbits_onesLoop]
    omega
  have h2 : ∀ b' : Buf, (writeLabel b' a).nbits = b'.nbits + (labelBits a).length := fun b' ↦ by
    rw [show writeLabel b' a = (labelLoop (a + 1) b' ((a + 1).log2 / 64)).pushBits
      ((a + 1) >>> (64 * ((a + 1).log2 / 64))).toUInt64 ((a + 1).log2 % 64) from rfl,
      nbits_pushBits, nbits_labelLoop, labelBits, lowBits_length]
    omega
  have h3 : ∀ (b' : Buf) (n : ℕ), (writeNat b' n).nbits = b'.nbits + (natBits n).length :=
    fun b' n ↦ by
      simp only [writeNat, Buf.pushBitsRev, Buf.pushBit, nbits_pushBits, natBits,
        List.length_append, List.length_replicate, List.length_cons, List.length_reverse,
        lowBits_length, Nat.succ_eq_add_one]
      omega
  rw [writeNode, h2, h3, show ((b.pushOnes k).pushBit false).nbits = b.nbits + k + 1 by
    rw [Buf.pushBit, nbits_pushBits, h1], nodeBits]
  simp only [List.length_append, List.length_replicate, List.length_cons]
  omega

theorem nbits_encodeInto : ∀ t b, (encodeInto t b).nbits = b.nbits + (treeBits t).length := by
  refine Geb.RoseTree.ind fun a cs ih b ↦ ?_
  have he : encodeInto (Geb.RoseTree.node a cs) b =
      (cs.map encodeInto).foldl (fun b k ↦ k b) (writeNode b cs.length a) := by
    delta encodeInto
    rw [Geb.RoseTree.elim_node, List.length_map]
  have hf : ∀ (ds : List (Geb.RoseTree ℕ)), (∀ d ∈ ds, ∀ b, (encodeInto d b).nbits =
      b.nbits + (treeBits d).length) → ∀ b : Buf,
      ((ds.map encodeInto).foldl (fun (b : Buf) (k : Buf → Buf) ↦ k b) b).nbits =
      b.nbits + ((ds.map treeBits).flatten).length := by
    intro ds
    refine List.rec (fun _ b ↦ by simp) (fun d ds ih' h b ↦ ?_) ds
    simp only [List.map_cons, List.foldl_cons, List.flatten_cons, List.length_append]
    rw [ih' (fun d' hd' ↦ h d' (List.mem_cons_of_mem _ hd')), h d List.mem_cons_self]
    omega
  rw [he, hf cs ih, nbits_writeNode, treeBits_node, List.length_append]
  omega

/-- The bit count of a tree's serialization is the length of the tree's bits. -/
theorem nbits_encode (t : Geb.RoseTree ℕ) : (encode t).nbits = (treeBits t).length := by
  rw [encode, nbits_encodeInto]
  simp [Buf.empty]

/-- A tree whose bits number fewer than {lit}`2 ^ 64` has labels within the writer's bound. -/
theorem labelsFit_of_length : ∀ t : Geb.RoseTree ℕ, (treeBits t).length < 2 ^ 64 → LabelsFit t := by
  refine Geb.RoseTree.ind fun a cs ih h ↦ ?_
  rw [treeBits_node, List.length_append] at h
  rw [labelsFit_node]
  refine ⟨?_, fun c hc ↦ ih c hc ?_⟩
  · have : (labelBits a).length + 2 ≤ (nodeBits cs.length a).length := by
      simp only [nodeBits, natBits, List.length_append, List.length_replicate, List.length_cons]
      omega
    rw [labelBits, lowBits_length] at this
    omega
  · have : (treeBits c).length ≤ ((cs.map treeBits).flatten).length :=
      List.Sublist.length_le (List.sublist_flatten_of_mem (List.mem_map_of_mem hc))
    omega

end Geb.Packed

end
