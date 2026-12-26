/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import Geb.Prototypes.Kernel.Image
public import Geb.Prototypes.RoseTree.PackedShared
public import Geb.Prototypes.RoseTree.PackedWords

set_option doc.verso true

/-!
# The decoder sharing equal subtrees is the decoder

{name}`Geb.Packed.decodeShared` gives the tree {name}`Geb.Packed.decode` gives, for every buffer
whose count is below {lit}`2 ^ 64`; so {name}`Geb.Kernel.readImageShared` reads every image as
{name}`Geb.Kernel.readImage` does, an image's count being eight bytes.

The bound is necessary. {name}`Geb.Packed.readHeader` rejects a delta code of more than
sixty-four leading zeros, or a length field of more than sixty-four bits, since the label that
follows would be longer than any such buffer; the stream reader reads such a code. The buffer
whose bytes are eight zero bytes and then the byte {lit}`4`, with a count of
{lit}`1 + 65 + 1 + 65 + (2 ^ 65 - 1) + (2 ^ (2 ^ 65 - 1) - 1)` bits, bits past its bytes reading
as zero, is a leaf whose delta code has sixty-five leading zeros: {name}`Geb.Packed.decode`
gives the leaf, and {name}`Geb.Packed.decodeShared` none.

The proof relates the two readers before each node's header. The header reader reads a header
exactly where the bits from the position are a node's header ({lit}`readHeader_sound`,
{lit}`readHeader_complete`), and the stream reader at the beginning of a node either reads a
node's header or does not finish ({lit}`header_or_unfinished`). The table of distinct subtrees
stays sound for a numbering of its entries ({lit}`Shared.place_sound`), so a node placed in it is
the node of its label over its children; the sharing reader's frames are then the stream
reader's, and its closing of frames after a leaf is {name}`Geb.Packed.close`.

## Main statements

* {lit}`Packed.decodeShared_eq` — the decoder sharing equal subtrees is the decoder, below
  {lit}`2 ^ 64` bits.
* {lit}`Kernel.readImageShared_eq` — the image reader sharing equal subtrees is the image
  reader.

## Tags

serialization, decoder, sharing, hash-consing, simulation
-/

@[expose] public section

namespace Geb.Packed

open Geb.RoseTree (node)

namespace Shared

/-- An entry a table holds, in one of its buckets. -/
def Holds (t : Shared) (e : (ℕ × List ℕ) × Numbered) : Prop := ∃ l ∈ t.buckets.toList, e ∈ l

/-- A numbered tree named by a numbering below a bound: its number is below the bound and the
numbering gives its tree. -/
def Named (f : ℕ → Geb.RoseTree ℕ) (m : ℕ) (c : Numbered) : Prop := c.1 < m ∧ f c.1 = c.2

/-- A table sound for a numbering: each entry's tree is the node of its key's label over the
trees its key's numbers name, and is named by its own number, every number below the size. -/
def Sound (t : Shared) (f : ℕ → Geb.RoseTree ℕ) : Prop :=
  ∀ e, t.Holds e → e.2.2 = node e.1.1 (e.1.2.map f) ∧ Named f t.size e.2 ∧ ∀ x ∈ e.1.2, x < t.size

theorem mem_toList_iff {α : Type} (a : Array α) (l : α) :
    l ∈ a.toList ↔ ∃ i, ∃ h : i < a.size, a[i] = l := by
  rw [List.mem_iff_getElem]; simp

theorem holds_modify {α : Type} (a : Array (List α)) (j : ℕ) (g : List α → List α) (l : List α)
    (h : l ∈ (a.modify j g).toList) : l ∈ a.toList ∨ ∃ l0 ∈ a.toList, l = g l0 := by
  obtain ⟨i, hi, rfl⟩ := (mem_toList_iff _ _).mp h
  rw [Array.getElem_modify]
  have hi' : i < a.size := by simpa using hi
  split_ifs
  · exact Or.inr ⟨a[i], (mem_toList_iff _ _).mpr ⟨i, hi', rfl⟩, rfl⟩
  · exact Or.inl ((mem_toList_iff _ _).mpr ⟨i, hi', rfl⟩)

theorem holds_empty (e) : ¬ empty.Holds e := by
  rintro ⟨l, hl, he⟩
  change l ∈ (Array.replicate 1024 []).toList at hl
  rw [Array.toList_replicate, List.mem_replicate] at hl
  rw [hl.2] at he
  exact List.not_mem_nil he

theorem lookup_mem {β : Type} (key : ℕ × List ℕ) (v : β) :
    ∀ l : List ((ℕ × List ℕ) × β), l.lookup key = some v → (key, v) ∈ l
  | [], h => nomatch h
  | (k, w) :: l, h => by
    unfold List.lookup at h
    split at h
    · rename_i hk
      cases h; rw [eq_of_beq hk]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem key v l h)

theorem holds_find? (t : Shared) (key) (v) (h : t.find? key = some v) : t.Holds (key, v) := by
  unfold find? at h
  by_cases hi : bucket t.buckets.size key < t.buckets.size
  · rw [getElem!_pos t.buckets _ hi] at h
    exact ⟨_, (mem_toList_iff _ _).mpr ⟨_, hi, rfl⟩, lookup_mem _ _ _ h⟩
  · rw [getElem!_neg t.buckets _ hi] at h
    exact nomatch h

theorem holds_spread (bs : Array (List ((ℕ × List ℕ) × Numbered))) (n : ℕ) (e)
    (h : ∃ l ∈ (spread bs n).toList, e ∈ l) : ∃ l ∈ bs.toList, e ∈ l := by
  let P : Array (List ((ℕ × List ℕ) × Numbered)) → Prop :=
    fun acc ↦ ∀ e, (∃ l ∈ acc.toList, e ∈ l) → ∃ l ∈ bs.toList, e ∈ l
  have step : ∀ (acc : Array (List ((ℕ × List ℕ) × Numbered))) (e' : (ℕ × List ℕ) × Numbered),
      (∃ l ∈ bs.toList, e' ∈ l) → P acc → P (acc.modify (bucket n e'.1) (e' :: ·)) := by
    intro acc e' he' hP e ⟨l, hl, hel⟩
    rcases holds_modify _ _ _ _ hl with hl | ⟨l0, hl0, rfl⟩
    · exact hP e ⟨l, hl, hel⟩
    · rcases List.mem_cons.mp hel with rfl | hel
      · exact he'
      · exact hP e ⟨l0, hl0, hel⟩
  have h0 : P (Array.replicate n []) := by
    rintro e ⟨l, hl, hel⟩
    simp [Array.toList_replicate, List.mem_replicate] at hl
    simp [hl.2] at hel
  have : P (spread bs n) := by
    unfold spread
    rw [← Array.foldl_toList]
    suffices ∀ (ls : List (List ((ℕ × List ℕ) × Numbered))), (∀ l ∈ ls, l ∈ bs.toList) →
        ∀ acc, P acc → P (ls.foldl (fun acc l ↦
          l.foldl (fun acc e ↦ acc.modify (bucket n e.1) (e :: ·)) acc) acc) from
      this _ (fun _ h ↦ h) _ h0
    intro ls
    induction ls with
    | nil => intro _ acc h; exact h
    | cons l ls ih =>
      intro hls acc hacc
      refine ih (fun l' h ↦ hls l' (List.mem_cons_of_mem _ h)) _ ?_
      have hl := hls l List.mem_cons_self
      suffices ∀ (es : List ((ℕ × List ℕ) × Numbered)), (∀ e ∈ es, e ∈ l) → ∀ acc, P acc →
          P (es.foldl (fun acc e ↦ acc.modify (bucket n e.1) (e :: ·)) acc) from
        this l (fun _ h ↦ h) acc hacc
      intro es
      induction es with
      | nil => intro _ acc h; exact h
      | cons e es ih' =>
        intro hes acc hacc
        exact ih' (fun e' h ↦ hes e' (List.mem_cons_of_mem _ h)) _
          (step acc e ⟨l, hl, hes e List.mem_cons_self⟩ hacc)
  exact this e h

theorem holds_insert (t : Shared) (key) (v) (e) (h : (t.insert key v).Holds e) :
    t.Holds e ∨ e = (key, v) := by
  obtain ⟨l, hl, hel⟩ := h
  rcases holds_modify _ _ _ _ hl with hl | ⟨l0, hl0, rfl⟩
  · split_ifs at hl
    · exact Or.inl (holds_spread _ _ _ ⟨l, hl, hel⟩)
    · exact Or.inl ⟨l, hl, hel⟩
  · rcases List.mem_cons.mp hel with rfl | hel
    · exact Or.inr rfl
    · split_ifs at hl0
      · exact Or.inl (holds_spread _ _ _ ⟨l0, hl0, hel⟩)
      · exact Or.inl ⟨l0, hl0, hel⟩

theorem sound_empty (f : ℕ → Geb.RoseTree ℕ) : empty.Sound f := fun e h ↦ absurd h (holds_empty e)

/-- A node placed in a sound table is the node of its label over the trees of its children, and
the table it leaves is sound for a numbering that names every tree the first did. -/
theorem place_sound (t : Shared) (f : ℕ → Geb.RoseTree ℕ) (hI : t.Sound f) (label : ℕ)
    (cs : List Numbered) (hc : ∀ c ∈ cs, Named f t.size c) :
    ∃ f', (t.place label cs).2.Sound f' ∧ (t.place label cs).1.2 = node label (cs.map (·.2)) ∧
      Named f' (t.place label cs).2.size (t.place label cs).1 ∧
      ∀ c, Named f t.size c → Named f' (t.place label cs).2.size c := by
  have hmap : (cs.map (·.1)).map f = cs.map (·.2) := by
    rw [List.map_map]; exact List.map_congr_left fun c h ↦ (hc c h).2
  unfold place
  dsimp only
  split
  · rename_i n hn
    obtain ⟨h1, h2, _⟩ := hI _ (holds_find? _ _ _ hn)
    exact ⟨f, hI, by rw [h1, hmap], h2, fun _ h ↦ h⟩
  · let f' : ℕ → Geb.RoseTree ℕ := fun x ↦ if x = t.size then node label (cs.map (·.2)) else f x
    have hsz : (t.insert (label, cs.map (·.1)) (t.size, node label (cs.map (·.2)))).size =
        t.size + 1 := rfl
    have hag : ∀ x, x < t.size → f' x = f x := fun x hx ↦ by simp [f', show x ≠ t.size by omega]
    refine ⟨f', fun e he ↦ ?_, rfl, ?_, fun c hc ↦ ?_⟩
    · rw [hsz]
      rcases holds_insert _ _ _ _ he with he | rfl
      · obtain ⟨h1, h2, h3⟩ := hI e he
        refine ⟨?_, ⟨by have := h2.1; omega, by rw [hag _ h2.1]; exact h2.2⟩,
          fun x hx ↦ by have := h3 x hx; omega⟩
        rw [h1]; congr 1; exact List.map_congr_left fun x hx ↦ (hag x (h3 x hx)).symm
      · refine ⟨?_, ⟨by simp, by simp [f']⟩, fun x hx ↦ ?_⟩
        · simp only; rw [← hmap]; congr 1
          exact List.map_congr_left fun x hx ↦ by
            obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hx; exact (hag _ (hc c hcm).1).symm
        · obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hx; have := (hc c hcm).1; omega
    · exact ⟨show t.size < t.size + 1 by omega, by simp [f']⟩
    · exact ⟨show c.1 < t.size + 1 by have := hc.1; omega, by rw [hag _ hc.1]; exact hc.2⟩

end Shared

/-- The scan of a loop that advances a position while a predicate holds at it, for as many
steps as a list's elements: the predicate holds from the start to the result, and fails at the
result unless the steps ran out. -/
theorem forIn_scan (q : ℕ → Bool) : ∀ (xs : List ℕ) (j : ℕ),
    let r := (forIn xs j (fun _ j ↦ if q j = true then pure (ForInStep.yield (j + 1))
      else pure (ForInStep.done j)) : Id ℕ).run
    (∀ u, j ≤ u → u < r → q u = true) ∧ j ≤ r ∧ (q r = false ∨ r = j + xs.length)
  | [], j => ⟨fun _ hu hur ↦ absurd hur (Nat.not_lt.mpr hu), le_rfl, Or.inr rfl⟩
  | x :: xs, j => by
    simp only [List.forIn_cons]
    by_cases hq : q j = true
    · simp only [hq, ↓reduceIte, pure_bind]
      obtain ⟨h1, h2, h3⟩ := forIn_scan q xs (j + 1)
      refine ⟨fun u hu hur ↦ ?_, by omega, ?_⟩
      · rcases Nat.eq_or_lt_of_le hu with rfl | hu
        · exact hq
        · exact h1 u hu hur
      · rcases h3 with h3 | h3
        · exact Or.inl h3
        · exact Or.inr (by simp only [List.length_cons]; omega)
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact ⟨fun u hu hur ↦ by simp at hur; omega, le_rfl, Or.inl (by simpa using hq)⟩

theorem getBit_ge (b : Buf) (u : ℕ) (h : b.nbits ≤ u) : b.getBit u = false := by
  rw [getBit_eq]; simp [show ¬ u < b.nbits by omega]

/-- A loop over a range of step one is the loop over its list. -/
theorem forIn_range {β : Type} (i n : ℕ) (b : β) (f : ℕ → β → Id (ForInStep β)) :
    forIn [i:n] b f = forIn (List.range' i (n - i)) b f := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.add_sub_cancel,
    Nat.div_one]

/-- The arity's count: the ones from a position before the first zero bit. -/
theorem countOnes_spec (b : Buf) (i : ℕ) : ∃ r, countOnes b i = (r - i, r + 1) ∧ i ≤ r ∧
    (∀ u, i ≤ u → u < r → b.getBit u = true) ∧ b.getBit r = false := by
  obtain ⟨h1, h2, h3⟩ := forIn_scan b.getBit (List.range' i (b.nbits - i)) i
  refine ⟨_, ?_, h2, h1, ?_⟩
  · unfold countOnes
    simp only [forIn_range]
    rfl
  · rcases h3 with h3 | h3
    · exact h3
    · exact getBit_ge _ _ (by simp at h3; omega)

/-- The delta code's count: the zeros from a position before the first one bit, which lies
within the count where the count is some. -/
theorem countZeros_spec (b : Buf) (i : ℕ) : ∃ r, i ≤ r ∧
    (∀ u, i ≤ u → u < r → b.getBit u = false) ∧
    countZeros b i = (if r < b.nbits then some (r - i, r + 1) else none) ∧
    (r < b.nbits → b.getBit r = true) := by
  obtain ⟨h1, h2, h3⟩ := forIn_scan (fun j ↦ !b.getBit j) (List.range' i (b.nbits - i)) i
  refine ⟨_, h2, fun u hu hur ↦ by simpa using h1 u hu hur, ?_, fun hr ↦ ?_⟩
  · unfold countZeros
    simp only [forIn_range]
    have : (fun (_ : ℕ) (j : ℕ) ↦ if b.getBit j = true then (pure (ForInStep.done j) : Id _)
        else pure (ForInStep.yield (j + 1))) =
        fun _ j ↦ if (!b.getBit j) = true then pure (ForInStep.yield (j + 1))
          else pure (ForInStep.done j) := by
      funext _ j; cases b.getBit j <;> rfl
    rw [this]
    rfl
  · rcases h3 with h3 | h3
    · simpa using h3
    · rw [List.length_range'] at h3; omega

theorem lowBits_getElem (v k t : ℕ) (h : t < (lowBits v k).length) :
    (lowBits v k)[t] = v.testBit t := by simp [lowBits]

/-- Numbers below a power of two with equal bits below it are equal. -/
theorem eq_of_lowBits {x y k : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k)
    (h : lowBits x k = lowBits y k) : x = y := by
  refine Nat.eq_of_testBit_eq fun t ↦ ?_
  by_cases ht : t < k
  · have := congrArg (fun l ↦ l[t]?) h
    simpa [lowBits, ht] using this
  · rw [Nat.testBit_eq_false_of_lt (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_eq_false_of_lt (hy.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem lowBits_eq_replicate (v c : ℕ) (x : Bool) (h : ∀ t < c, v.testBit t = x) :
    lowBits v c = List.replicate c x := by
  refine List.eq_replicate_iff.mpr ⟨lowBits_length _ _, fun y hy ↦ ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
  exact h t (List.mem_range.mp ht)

theorem lowBits_div_append (v p x y : ℕ) :
    lowBits (v / 2 ^ p) (x + y) = lowBits (v / 2 ^ p) x ++ lowBits (v / 2 ^ (p + x)) y := by
  rw [lowBits_append, Nat.div_div_eq_div_mul, ← pow_add]

theorem lowBits_one (v : ℕ) : lowBits v 1 = [v.testBit 0] := rfl

theorem lowBits_pow_add (v k : ℕ) : lowBits (2 ^ k + v) k = lowBits v k := by
  rw [← lowBits_mod, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, lowBits_mod]

theorem log2_pow_add (k v : ℕ) (hv : v < 2 ^ k) : (2 ^ k + v).log2 = k := by
  have h0 : 2 ^ k + v ≠ 0 := by have := Nat.two_pow_pos k; omega
  refine le_antisymm (Nat.lt_succ_iff.mp ((Nat.log2_lt h0).mpr ?_))
    ((Nat.le_log2 h0).mpr (by omega))
  rw [pow_succ]; omega

/-- The bits of a buffer from a position within its count. -/
theorem drop_toList (b : Buf) (i : ℕ) (hi : i ≤ b.nbits) :
    b.toList.drop i = lowBits (valOf b.bytes.data.toList / 2 ^ i) (b.nbits - i) := by
  rw [toList_eq, show b.nbits = i + (b.nbits - i) by omega, lowBits_append, List.drop_left'
    (lowBits_length _ _), Nat.add_sub_cancel_left]

theorem readBitsRev_spec (b : Buf) (u k : ℕ) (hk : k ≤ 64) :
    lowBits (b.readBitsRev u k).toNat k = (lowBits (valOf b.bytes.data.toList / 2 ^ u) k).reverse ∧
      (b.readBitsRev u k).toNat < 2 ^ k := by
  refine ⟨by rw [Buf.readBitsRev, lowBits_reverseBits _ _ hk, lowBits_readBits _ _ _ hk], ?_⟩
  refine Nat.lt_pow_two_of_testBit _ fun j hj ↦ ?_
  rw [Buf.readBitsRev, show Buf.reverseBits (b.readBits u k) k = revLoop (b.readBits u k) k k
    from rfl, testBit_revLoop _ _ hk k le_rfl]
  simp [show ¬ j < k by omega]

theorem testBit_readField (b : Buf) (u k t : ℕ) :
    (readField b u k).testBit t =
      (decide (t < k) && (valOf b.bytes.data.toList).testBit (u + t)) := by
  have step : ∀ m, (Nat.fold m (fun w _ acc ↦ acc ||| ((b.readBits (u + 64 * w)
      (min 64 (k - 64 * w))).toNat <<< (64 * w))) 0).testBit t =
      (decide (t < min k (64 * m)) && (valOf b.bytes.data.toList).testBit (u + t)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.fold_succ, Nat.testBit_or, ih, Nat.testBit_shiftLeft,
        testBit_readBits _ _ _ (by omega)]
      by_cases h1 : t < 64 * m
      · simp only [show ¬ t ≥ 64 * m by omega, decide_false, Bool.false_and, Bool.or_false]
        by_cases h2 : t < k
        · simp [h2, show t < 64 * m by omega, show t < 64 * (m + 1) by omega]
        · simp [h2]
      · simp only [show t ≥ 64 * m by omega, decide_true, Bool.true_and,
          show u + 64 * m + (t - 64 * m) = u + t by omega]
        by_cases h2 : t < k
        · by_cases h3 : t < 64 * (m + 1)
          · simp [h2, h3, h1, show t - 64 * m < min 64 (k - 64 * m) by omega]
          · simp [h1, show ¬ t - 64 * m < min 64 (k - 64 * m) by omega,
              show ¬ (t < k ∧ t < 64 * (m + 1)) by omega]
        · simp [h1, show ¬ t - 64 * m < min 64 (k - 64 * m) by omega, h2]
  unfold readField
  rw [step]
  congr 2
  exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩

theorem readField_spec (b : Buf) (u k : ℕ) :
    lowBits (readField b u k) k = lowBits (valOf b.bytes.data.toList / 2 ^ u) k ∧
      readField b u k < 2 ^ k := by
  refine ⟨lowBits_congr _ _ _ fun t ht ↦ ?_, Nat.lt_pow_two_of_testBit _ fun t ht ↦ ?_⟩
  · rw [testBit_readField, Nat.testBit_div_two_pow]; simp [ht, Nat.add_comm]
  · rw [testBit_readField]; simp [show ¬ t < k by omega]

/-- A buffer holds a list of bits from a position, within its count. -/
def Reads (b : Buf) (p : ℕ) (xs : List Bool) : Prop :=
  p + xs.length ≤ b.nbits ∧ ∀ t (h : t < xs.length), b.getBit (p + t) = xs[t]

theorem reads_append (b : Buf) (p : ℕ) (xs ys : List Bool) :
    Reads b p (xs ++ ys) ↔ Reads b p xs ∧ Reads b (p + xs.length) ys := by
  constructor
  · rintro ⟨hl, h⟩
    simp only [List.length_append] at hl
    refine ⟨⟨by omega, fun t ht ↦ ?_⟩, ⟨by omega, fun t ht ↦ ?_⟩⟩
    · rw [h t (by rw [List.length_append]; omega), List.getElem_append_left ht]
    · rw [Nat.add_assoc, h _ (by rw [List.length_append]; omega),
        List.getElem_append_right (by omega)]
      congr 1
      exact Nat.add_sub_cancel_left ..
  · rintro ⟨⟨hl1, h1⟩, ⟨hl2, h2⟩⟩
    refine ⟨by rw [List.length_append]; omega, fun t ht ↦ ?_⟩
    by_cases htx : t < xs.length
    · rw [h1 t htx, List.getElem_append_left htx]
    · have := h2 (t - xs.length) (by rw [List.length_append] at ht; omega)
      rw [show p + xs.length + (t - xs.length) = p + t by omega] at this
      rw [this, List.getElem_append_right (by omega)]

theorem reads_replicate (b : Buf) (p c : ℕ) (x : Bool) :
    Reads b p (List.replicate c x) ↔ p + c ≤ b.nbits ∧ ∀ t < c, b.getBit (p + t) = x := by
  simp [Reads]

theorem reads_single (b : Buf) (p : ℕ) (x : Bool) :
    Reads b p [x] ↔ p < b.nbits ∧ b.getBit p = x :=
  ⟨fun h ↦ ⟨h.1, h.2 0 Nat.one_pos⟩, fun h ↦ ⟨h.1, fun t ht ↦ by
    obtain rfl : t = 0 := by rw [List.length_singleton] at ht; omega
    exact h.2⟩⟩

theorem reads_lowBits (b : Buf) (p k : ℕ) (h : p + k ≤ b.nbits) :
    Reads b p (lowBits (valOf b.bytes.data.toList / 2 ^ p) k) := by
  refine ⟨by simp [lowBits_length]; omega, fun t ht ↦ ?_⟩
  rw [lowBits_getElem, Nat.testBit_div_two_pow, getBit_eq, Nat.add_comm t p]
  simp only [lowBits_length] at ht
  simp [show p + t < b.nbits by omega]

theorem reads_unique (b : Buf) (p : ℕ) (xs ys : List Bool) (hx : Reads b p xs) (hy : Reads b p ys)
    (hl : xs.length = ys.length) : xs = ys :=
  List.ext_getElem hl fun t h1 h2 ↦ by rw [← hx.2 t h1, ← hy.2 t h2]

theorem reads_eq_lowBits (b : Buf) (p : ℕ) (xs : List Bool) (h : Reads b p xs) :
    xs = lowBits (valOf b.bytes.data.toList / 2 ^ p) xs.length :=
  reads_unique b p _ _ h (reads_lowBits b p _ h.1) (lowBits_length _ _).symm

theorem reads_drop (b : Buf) (p : ℕ) (xs : List Bool) (h : Reads b p xs) :
    b.toList.drop p = xs ++ b.toList.drop (p + xs.length) := by
  have := h.1
  rw [drop_toList _ _ (by omega), drop_toList _ _ h.1, reads_eq_lowBits b p xs h,
    lowBits_length, ← lowBits_div_append, show xs.length + (b.nbits - (p + xs.length)) =
      b.nbits - p by have := h.1; omega]

theorem reads_of_drop (b : Buf) (p : ℕ) (xs ys : List Bool) (hp : p ≤ b.nbits)
    (h : b.toList.drop p = xs ++ ys) : Reads b p xs := by
  have hl := congrArg List.length h
  simp only [List.length_drop, Buf.toList, List.length_map, List.length_range,
    List.length_append] at hl
  refine ⟨by omega, fun t ht ↦ ?_⟩
  have := congrArg (fun l ↦ l[t]?) h
  simp only [List.getElem?_drop, Buf.toList, List.getElem?_map, List.getElem?_range
    (show p + t < b.nbits by omega), Option.map_some, List.getElem?_append_left ht,
    List.getElem?_eq_getElem ht, Option.some.injEq] at this
  exact this

/-- One node's header as its segments: the arity's ones and zero, the delta code's zeros and
one, its two fields, and the label's payload. -/
theorem nodeBits_eq (a l : ℕ) : nodeBits a l = List.replicate a true ++ [false] ++
    List.replicate (l + 1).log2.succ.log2.succ.log2 false ++ [true] ++
    (lowBits (l + 1).log2.succ.log2.succ (l + 1).log2.succ.log2.succ.log2).reverse ++
    (lowBits (l + 1).log2.succ (l + 1).log2.succ.log2).reverse ++
    lowBits (l + 1) (l + 1).log2 := by
  simp [nodeBits, natBits, labelBits]

/-- A header's segments by the values its fields hold: the arity's ones and zero, the delta
code's zeros and one, the size's low bits, the length's low bits and the payload. -/
def segs (k z v w u : ℕ) : List Bool :=
  List.replicate k true ++ [false] ++ List.replicate z false ++ [true] ++ (lowBits v z).reverse ++
    (lowBits w (2 ^ z + v - 1)).reverse ++ lowBits u (2 ^ (2 ^ z + v - 1) + w - 1)

/-- Every header the fields can hold is the header of its arity and label. -/
theorem segs_eq (k z v w u : ℕ) (hv : v < 2 ^ z) (hw : w < 2 ^ (2 ^ z + v - 1))
    (hu : u < 2 ^ (2 ^ (2 ^ z + v - 1) + w - 1)) :
    segs k z v w u = nodeBits k (u + 2 ^ (2 ^ (2 ^ z + v - 1) + w - 1) - 1) := by
  set s := 2 ^ z + v with hs
  set L := 2 ^ (s - 1) + w - 1 with hL
  have p1 := Nat.one_le_two_pow (n := L)
  have p2 := Nat.one_le_two_pow (n := s - 1)
  have p3 := Nat.one_le_two_pow (n := z)
  rw [nodeBits_eq, show u + 2 ^ L - 1 + 1 = 2 ^ L + u by omega, log2_pow_add L u hu,
    show L.succ = 2 ^ (s - 1) + w by omega, log2_pow_add _ _ hw,
    show (s - 1).succ = 2 ^ z + v by omega, log2_pow_add _ _ hv, lowBits_pow_add, lowBits_pow_add,
    lowBits_pow_add, segs]

theorem readHeader_sound (b : Buf) (i a l j : ℕ) (h : readHeader b i = some (a, l, j)) :
    Reads b i (nodeBits a l) ∧ j = i + (nodeBits a l).length := by
  obtain ⟨r, hr1, hir, hr2, hr3⟩ := countOnes_spec b i
  obtain ⟨r', hir', hr'2, hr'3, hr'4⟩ := countZeros_spec b (r + 1)
  unfold readHeader at h
  rw [hr1] at h
  dsimp only at h
  rw [hr'3] at h
  by_cases hz : r' < b.nbits
  swap
  · simp [hz] at h
  simp only [hz, ↓reduceIte, Option.bind_eq_bind, Option.bind_some] at h
  generalize hz' : r' - (r + 1) = z at h
  generalize hv : (b.readBitsRev (r' + 1) z).toNat = v at h
  generalize hs : 1 <<< z + v - 1 = s at h
  generalize hw : (b.readBitsRev (r' + 1 + z) s).toNat = w at h
  generalize hL : 1 <<< s + w - 1 = L at h
  split_ifs at h with h1 h2 h3 <;> cases h
  have ev := readBitsRev_spec b (r' + 1) z (by omega)
  have ew := readBitsRev_spec b (r' + 1 + z) s (by omega)
  generalize hu : readField b (r' + 1 + z + s) L = u
  have eu := readField_spec b (r' + 1 + z + s) L
  rw [hu] at eu
  rw [hv] at ev
  rw [hw] at ew
  rw [Nat.one_shiftLeft] at hs hL ⊢
  subst hs hL
  rw [← segs_eq (r - i) z v w u ev.2 ew.2 eu.2]
  have key : ∀ p q xs, p = q → Reads b p xs → Reads b q xs := fun _ _ _ h r ↦ h ▸ r
  unfold segs
  simp only [reads_append, List.length_append, List.length_replicate, List.length_reverse,
    lowBits_length, List.length_singleton]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, by omega⟩
  · exact (reads_replicate _ _ _ _).2 ⟨by omega, fun t ht ↦ hr2 _ (by omega) (by omega)⟩
  · exact (reads_single _ _ _).2 ⟨by omega, by rw [show i + (r - i) = r by omega]; exact hr3⟩
  · exact (reads_replicate _ _ _ _).2 ⟨by omega, fun t ht ↦ hr'2 _ (by omega) (by omega)⟩
  · exact (reads_single _ _ _).2 ⟨by omega, by
      rw [show i + (r - i + 1 + z) = r' by omega]; exact hr'4 hz⟩
  · rw [ev.1, List.reverse_reverse]
    exact key _ _ _ (by omega) (reads_lowBits b _ _ (by omega))
  · rw [ew.1, List.reverse_reverse]
    exact key _ _ _ (by omega) (reads_lowBits b _ _ (by omega))
  · rw [eu.1]
    exact key _ _ _ (by omega) (reads_lowBits b _ _ (by omega))

/-- Every label is the label of some fields. -/
theorem label_fields (l : ℕ) : ∃ z v w u, v < 2 ^ z ∧ w < 2 ^ (2 ^ z + v - 1) ∧
    u < 2 ^ (2 ^ (2 ^ z + v - 1) + w - 1) ∧ l = u + 2 ^ (2 ^ (2 ^ z + v - 1) + w - 1) - 1 := by
  obtain ⟨L, hL⟩ : ∃ L, (l + 1).log2 = L := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, (L + 1).log2 = M := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, (M + 1).log2 = z := ⟨_, rfl⟩
  have e1 := mod_log2_add (l + 1) (by omega)
  have e2 := mod_log2_add (L + 1) (by omega)
  have e3 := mod_log2_add (M + 1) (by omega)
  have b1 := Nat.mod_lt (l + 1) (Nat.two_pow_pos L)
  have b2 := Nat.mod_lt (L + 1) (Nat.two_pow_pos M)
  have b3 := Nat.mod_lt (M + 1) (Nat.two_pow_pos z)
  rw [hL] at e1
  rw [hM] at e2
  rw [hz] at e3
  have q1 : 2 ^ z + (M + 1) % 2 ^ z - 1 = M := by omega
  have q2 : 2 ^ M + (L + 1) % 2 ^ M - 1 = L := by omega
  refine ⟨z, (M + 1) % 2 ^ z, (L + 1) % 2 ^ M, (l + 1) % 2 ^ L, b3,
    by rw [q1]; exact b2, by rw [q1, q2]; exact b1, ?_⟩
  rw [q1, q2]
  omega

theorem readHeader_segs (b : Buf) (hN : b.nbits < 2 ^ 64) (i a z v w u : ℕ) (hv : v < 2 ^ z)
    (hw : w < 2 ^ (2 ^ z + v - 1)) (hu : u < 2 ^ (2 ^ (2 ^ z + v - 1) + w - 1))
    (h : Reads b i (segs a z v w u)) :
    readHeader b i = some (a, u + 2 ^ (2 ^ (2 ^ z + v - 1) + w - 1) - 1,
      i + (segs a z v w u).length) := by
  unfold segs at h
  simp only [reads_append, List.length_append, List.length_replicate, List.length_reverse,
    lowBits_length, List.length_singleton] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  rw [reads_replicate] at h0 h2
  rw [reads_single] at h1 h3
  have hz : z ≤ 64 := by
    refine (Nat.lt_or_ge 64 z).elim (fun hc ↦ ?_) id
    have : 2 ^ 65 ≤ 2 ^ z := Nat.pow_le_pow_right (by decide) (by omega)
    have := h6.1
    simp only [lowBits_length] at this
    omega
  have hs : 2 ^ z + v - 1 ≤ 64 := by
    refine (Nat.lt_or_ge 64 (2 ^ z + v - 1)).elim (fun hc ↦ ?_) id
    have : 2 ^ 65 ≤ 2 ^ (2 ^ z + v - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have := h6.1
    simp only [lowBits_length] at this
    omega
  obtain ⟨r, hr1, hir, hr2, hr3⟩ := countOnes_spec b i
  obtain rfl : r = i + a := by
    rcases lt_trichotomy r (i + a) with hc | hc | hc
    · have := h0.2 (r - i) (by omega)
      rw [show i + (r - i) = r by omega, hr3] at this
      cases this
    · exact hc
    · have := hr2 (i + a) (by omega) hc
      rw [h1.2] at this
      cases this
  obtain ⟨r', hir', hr'2, hr'3, hr'4⟩ := countZeros_spec b (i + a + 1)
  obtain rfl : r' = i + a + 1 + z := by
    rcases lt_trichotomy r' (i + a + 1 + z) with hc | hc | hc
    · have := h2.2 (r' - (i + a + 1)) (by omega)
      rw [show i + (a + 1) + (r' - (i + a + 1)) = r' by omega, hr'4 (by omega)] at this
      cases this
    · exact hc
    · have := hr'2 (i + a + 1 + z) (by omega) hc
      rw [show i + a + 1 + z = i + (a + 1 + z) by omega, h3.2] at this
      cases this
  have field : ∀ p k x y, x < 2 ^ k → y < 2 ^ k → Reads b p (lowBits x k) →
      lowBits y k = lowBits (valOf b.bytes.data.toList / 2 ^ p) k → y = x := by
    intro p k x y hx hy hr he
    have := reads_eq_lowBits b p _ hr
    rw [lowBits_length] at this
    exact eq_of_lowBits hy hx (he.trans this.symm)
  have rev : ∀ p k x, Reads b p (lowBits x k).reverse → k ≤ 64 → x < 2 ^ k →
      (b.readBitsRev p k).toNat = x := by
    intro p k x hr hk hx
    have e := readBitsRev_spec b p k hk
    have := reads_eq_lowBits b p _ hr
    rw [List.length_reverse, lowBits_length] at this
    rw [← this, List.reverse_reverse] at e
    exact eq_of_lowBits e.2 hx e.1
  have ev := rev _ _ _ h4 hz hv
  have ew := rev _ _ _ h5 hs hw
  have eu := field _ _ _ _ hu (readField_spec _ _ _).2 h6 (readField_spec _ _ _).1
  unfold readHeader
  rw [hr1]
  dsimp only
  simp only [hr'3, show i + a + 1 + z < b.nbits by omega, ↓reduceIte, Option.bind_eq_bind,
    Option.bind_some]
  rw [show i + a - i = a by omega, show i + a + 1 + z - (i + a + 1) = z by omega]
  rw [show i + (a + 1 + z + 1) = i + a + 1 + z + 1 by omega] at ev
  rw [show i + (a + 1 + z + 1 + z) = i + a + 1 + z + 1 + z by omega] at ew
  rw [show i + (a + 1 + z + 1 + z + (2 ^ z + v - 1)) = i + a + 1 + z + 1 + z + (2 ^ z + v - 1)
    by omega] at eu
  simp only [Nat.one_shiftLeft, ev, ew, eu, show ¬ 64 < z by omega,
    show ¬ 64 < 2 ^ z + v - 1 by omega, ↓reduceIte]
  have := h6.1
  simp only [lowBits_length] at this
  split_ifs with hc
  · simp only [segs, List.length_append, List.length_replicate, List.length_reverse,
      lowBits_length, List.length_singleton, Option.some.injEq, Prod.mk.injEq, true_and]
    omega
  · omega

/-- The header reader reads every node's header within a count below {lit}`2^64`. -/
theorem readHeader_complete (b : Buf) (hN : b.nbits < 2 ^ 64) (i a l : ℕ)
    (h : Reads b i (nodeBits a l)) :
    readHeader b i = some (a, l, i + (nodeBits a l).length) := by
  obtain ⟨z, v, w, u, hv, hw, hu, rfl⟩ := label_fields l
  rw [← segs_eq a z v w u hv hw hu] at h ⊢
  exact readHeader_segs b hN i a z v w u hv hw hu h

/-- A list is a run of one bit, or a run of it followed by the other bit. -/
theorem split_run (x : Bool) : ∀ xs : List Bool,
    xs = List.replicate xs.length x ∨ ∃ k ys, xs = List.replicate k x ++ (!x) :: ys
  | [] => .inl rfl
  | y :: ys => by
    by_cases hy : y = x
    · subst hy
      rcases split_run y ys with h | ⟨k, zs, h⟩
      · exact .inl (by rw [List.length_cons, List.replicate_succ, ← h])
      · exact .inr ⟨k + 1, zs, by rw [List.replicate_succ, List.cons_append, ← h]⟩
    · exact .inr ⟨0, ys, by cases x <;> cases y <;> simp_all⟩

/-- Every list of bits is the low bits of a number below its power of two. -/
theorem exists_lowBits : ∀ xs : List Bool, ∃ v < 2 ^ xs.length, lowBits v xs.length = xs
  | [] => ⟨0, by decide, rfl⟩
  | x :: xs => by
    obtain ⟨v, hv, h⟩ := exists_lowBits xs
    refine ⟨x.toNat + 2 * v, ?_, ?_⟩
    · rw [List.length_cons, pow_succ]
      have := Bool.toNat_le x
      omega
    · rw [List.length_cons, lowBits_succ_cons, show (x.toNat + 2 * v) / 2 = v by
        have := Bool.toNat_le x; omega, h]
      cases x <;> simp

/-- A list of at least {lit}`w` bits is the reversed low bits of a number, then the rest. -/
theorem split_field (xs : List Bool) (w : ℕ) (h : w ≤ xs.length) :
    ∃ v < 2 ^ w, xs = (lowBits v w).reverse ++ xs.drop w := by
  obtain ⟨v, hv, he⟩ := exists_lowBits (xs.take w).reverse
  rw [List.length_reverse, List.length_take, Nat.min_eq_left h] at hv he
  exact ⟨v, hv, by rw [he, List.reverse_reverse, List.take_append_drop]⟩

theorem size_partial (top p S ar r) : ∀ (xs : List Bool) (w acc : ℕ), xs.length < w →
    (xs.foldl stepBit (settle ⟨.size w acc top, p, S, ar, r⟩)).mode ≠ .done
  | _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | [], w + 1, acc, _ => by rw [settle_size_succ]; nofun
  | x :: xs, w + 1, acc, h => by
    rw [settle_size_succ, List.foldl_cons]
    exact size_partial top p S ar r xs w _ (by rw [List.length_cons] at h; omega)

theorem len_partial (top p S ar r) : ∀ (xs : List Bool) (w acc : ℕ), xs.length < w →
    (xs.foldl stepBit (settle ⟨.len w acc top, p, S, ar, r⟩)).mode ≠ .done
  | _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | [], w + 1, acc, _ => by rw [settle_len_succ]; nofun
  | x :: xs, w + 1, acc, h => by
    rw [settle_len_succ, List.foldl_cons]
    exact len_partial top p S ar r xs w _ (by rw [List.length_cons] at h; omega)

theorem payload_partial (p S ar r) : ∀ (xs : List Bool) (w taken acc : ℕ), xs.length < w →
    (xs.foldl stepBit (settle ⟨.payload w taken acc, p, S, ar, r⟩)).mode ≠ .done
  | _, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | [], w + 1, _, _, _ => by rw [settle_payload_succ]; nofun
  | x :: xs, w + 1, taken, acc, h => by
    rw [settle_payload_succ, List.foldl_cons]
    exact payload_partial p S ar r xs w _ _ (by rw [List.length_cons] at h; omega)

/-- The reader at the beginning of a node either reads a node's header, or does not finish. -/
theorem header_or_unfinished (p S ar r) (hp : p ≠ 0) (xs : List Bool) :
    (∃ a l ys, xs = nodeBits a l ++ ys) ∨
      (xs.foldl stepBit ⟨.arity 0, p, S, ar, r⟩).mode ≠ .done := by
  rcases split_run true xs with h | ⟨k, xs, rfl⟩
  · right
    rw [h, ← List.append_nil (List.replicate _ _), ones_run]
    nofun
  rw [ones_run, Nat.zero_add, Bool.not_true, List.foldl_cons,
    show stepBit ⟨.arity k, p, S, ar, r⟩ false = ⟨.zeros 0, p - 1 + k, S, k, r⟩ by
      simp [stepBit, hp]; rfl]
  rcases split_run false xs with h | ⟨z, xs, rfl⟩
  · right
    rw [h, ← List.append_nil (List.replicate _ _), zeros_run]
    nofun
  rw [zeros_run, Nat.zero_add, Bool.not_false, List.foldl_cons,
    show stepBit ⟨.zeros z, p - 1 + k, S, k, r⟩ true =
      settle ⟨.size z 0 (1 <<< z), p - 1 + k, S, k, r⟩ from rfl]
  by_cases h1 : xs.length < z
  · exact .inr (size_partial _ _ _ _ _ _ _ _ h1)
  obtain ⟨v, hv, e1⟩ := split_field xs z (by omega)
  rw [e1, size_field, settle_size_zero, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hv,
    Nat.one_shiftLeft, Nat.add_comm v]
  generalize xs.drop z = xs at e1 ⊢
  by_cases h2 : xs.length < 2 ^ z + v - 1
  · exact .inr (len_partial _ _ _ _ _ _ _ _ h2)
  obtain ⟨w, hw, e2⟩ := split_field xs (2 ^ z + v - 1) (by omega)
  rw [e2, len_field, settle_len_zero, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hw,
    Nat.one_shiftLeft, Nat.add_comm w]
  generalize xs.drop (2 ^ z + v - 1) = xs at e2 ⊢
  by_cases h3 : xs.length < 2 ^ (2 ^ z + v - 1) + w - 1
  · exact .inr (payload_partial _ _ _ _ _ _ _ _ h3)
  obtain ⟨u, hu, e3⟩ := exists_lowBits (xs.take (2 ^ (2 ^ z + v - 1) + w - 1))
  rw [List.length_take, Nat.min_eq_left (by omega)] at hu e3
  refine .inl ⟨k, u + 2 ^ (2 ^ (2 ^ z + v - 1) + w - 1) - 1, xs.drop (2 ^ (2 ^ z + v - 1) + w - 1),
    ?_⟩
  rw [← segs_eq k z v w u hv hw hu, segs]
  conv_lhs => rw [← List.take_append_drop (2 ^ (2 ^ z + v - 1) + w - 1) xs, ← e3]
  simp

/-- A loop step's outcome: it stops where a property holds of what follows the loop, or it
continues where an invariant holds, with a lower measure. -/
def Step {σ β : Type} (P : β → Prop) (Q : σ → Prop) (μ : σ → ℕ) (k : σ → Id β) (s : σ) :
    ForInStep σ → Prop
  | .done s' => P (k s').run
  | .yield s' => Q s' ∧ μ s' < μ s

/-- A loop whose every step is a {name}`Step` ends where the property holds, when the measure
starts below the loop's length. -/
theorem loop_list {σ β : Type} (P : β → Prop) (Q : σ → Prop) (μ : σ → ℕ) (k : σ → Id β)
    (body : ℕ → σ → Id (ForInStep σ)) (hstep : ∀ x s, Q s → Step P Q μ k s (body x s).run) :
    ∀ (xs : List ℕ) (s : σ), Q s → μ s < xs.length → P (forIn xs s body >>= k).run
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | x :: xs, s, hs, h => by
    rw [List.forIn_cons]
    have := hstep x s hs
    generalize body x s = r at this ⊢
    rcases r with s' | s'
    · exact this
    · exact loop_list P Q μ k body hstep xs s' this.1
        (by have := this.2; rw [List.length_cons] at h; omega)

theorem loop_range {σ β : Type} (P : β → Prop) (Q : σ → Prop) (μ : σ → ℕ) (k : σ → Id β)
    (n : ℕ) (s : σ) (body : ℕ → σ → Id (ForInStep σ)) (hs : Q s) (hn : μ s < n)
    (hstep : ∀ x s, Q s → Step P Q μ k s (body x s).run) :
    P (forIn [:n] s body >>= k).run := by
  simp only [forIn_range]
  exact loop_list P Q μ k body hstep _ s hs (by rw [List.length_range']; omega)

/-- The stream reader's frames for the sharing reader's. -/
def frames (S : List SharedFrame) : List Frame :=
  S.map fun f ↦ ⟨f.label, f.remaining, f.done.map (·.2)⟩

/-- The number of trees still to read before a node's header, for the open frames. -/
def pend (S : List SharedFrame) : ℕ := (S.map (·.remaining - 1)).sum + 1

/-- The stream reader's result. -/
def out (st : St) : Option (Geb.RoseTree ℕ) :=
  match st.mode with
  | .done => st.result
  | _ => none

theorem decode_out (b : Buf) : decode b = out (b.toList.foldl stepBit St.init) := by
  rw [← run_eq]
  unfold decode out
  rcases run b with ⟨m, _, _, _, _⟩
  cases m <;> rfl

theorem out_unfinished (st : St) (h : st.mode ≠ .done) : out st = none := by
  unfold out
  split
  · contradiction
  · rfl

/-- The table names what the frames hold. -/
def Names (tbl : Shared) (f : ℕ → Geb.RoseTree ℕ) (S : List SharedFrame) : Prop :=
  tbl.Sound f ∧ ∀ fr ∈ S, ∀ c ∈ fr.done, Shared.Named f tbl.size c

/-- The sharing reader's state before a node's header: the stream reader from the position,
with the same frames, gives the decoder's result. -/
def Outer (b : Buf) (s : Option (Option (Geb.RoseTree ℕ)) × ℕ × Shared × List SharedFrame) :
    Prop :=
  s.1 = none ∧ s.2.1 ≤ b.nbits ∧ (∀ fr ∈ s.2.2.2, fr.remaining ≠ 0) ∧
    (∃ f, Names s.2.2.1 f s.2.2.2) ∧
    ∃ ar, out ((b.toList.drop s.2.1).foldl stepBit
      ⟨.arity 0, pend s.2.2.2, frames s.2.2.2, ar, none⟩) = decode b

/-- The sharing reader's state while it closes frames after a leaf: the stream reader's closing,
from the frames and the node being completed, gives a fixed outcome. -/
def Inner (C : Sum (List Frame × Geb.RoseTree ℕ) (List Frame)) (p : ℕ)
    (s : Option (Option (Geb.RoseTree ℕ)) × Shared × List SharedFrame × (ℕ × List Numbered)) :
    Prop :=
  s.1 = none ∧ (∀ fr ∈ s.2.2.1, fr.remaining ≠ 0) ∧
    (∃ f, Names s.2.1 f s.2.2.1 ∧ ∀ c ∈ s.2.2.2.2, Shared.Named f s.2.1.size c) ∧
    close (frames s.2.2.1) (node s.2.2.2.1 (s.2.2.2.2.map (·.2))) = C ∧ pend s.2.2.1 = p

/-- The decoder sharing equal subtrees gives the decoder's tree, for a count below
{lit}`2 ^ 64`. -/
theorem decodeShared_eq (b : Buf) (hN : b.nbits < 2 ^ 64) : decodeShared b = decode b := by
  unfold decodeShared
  refine loop_range (fun r ↦ r = decode b) (Outer b) (fun s ↦ b.nbits - s.2.1) _ _ _ _
    ⟨rfl, Nat.zero_le _, nofun, ⟨fun _ ↦ node 0 [], Shared.sound_empty _, nofun⟩, 0,
      by rw [decode_out]; rfl⟩ (by omega) ?_
  rintro x ⟨o, i, tbl, S⟩ ⟨rfl, hi, hrem, ⟨f, hf, hnamed⟩, ar, hdec⟩
  dsimp only at hi hrem hf hnamed hdec ⊢
  have hp0 : pend S ≠ 0 := by simp [pend]
  rcases hR : readHeader b i with _ | ⟨a, l, j⟩
  · simp only [Step]
    rcases header_or_unfinished _ _ ar none hp0 (b.toList.drop i) with ⟨a, l, ys, he⟩ | hu
    · rw [readHeader_complete b hN i a l (reads_of_drop b i _ _ hi he)] at hR
      cases hR
    · exact (hdec.symm.trans (out_unfinished _ hu)).symm
  obtain ⟨hrd, rfl⟩ := readHeader_sound b i a l j hR
  have hlen : 0 < (nodeBits a l).length := by
    rw [nodeBits, List.length_append, List.length_cons]
    omega
  have hj := hrd.1
  rw [reads_drop b i _ hrd, header_run _ _ _ _ _ hp0] at hdec
  by_cases ha : a = 0
  swap
  · simp only [ne_eq, ha, not_false_eq_true, ↓reduceIte, Step]
    refine ⟨⟨rfl, hj, fun fr hfr ↦ ?_, ⟨f, hf, fun fr hfr ↦ ?_⟩, a, ?_⟩, by dsimp only; omega⟩
    · rcases List.mem_cons.1 hfr with rfl | hfr
      · exact ha
      · exact hrem fr hfr
    · rcases List.mem_cons.1 hfr with rfl | hfr
      · nofun
      · exact hnamed fr hfr
    · rw [← hdec, finishNode_inner _ _ ha]
      congr 3
      simp only [pend, List.map_cons, List.sum_cons]
      omega
  subst ha
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  rw [finishNode_leaf _ _ rfl] at hdec
  refine loop_range _ (Inner (close (frames S) (node l [])) (pend S)) (fun s ↦ s.2.2.1.length) _ _
    _ _ ⟨rfl, hrem, ⟨f, ⟨hf, hnamed⟩, nofun⟩, rfl, rfl⟩ (by simp) ?_
  rintro y ⟨o, tbl, S', lab, cs⟩ ⟨rfl, hrem', ⟨f', ⟨hf', hn'⟩, hcs⟩, hC, hp⟩
  dsimp only at hrem' hf' hn' hcs hC hp ⊢
  obtain ⟨f'', hs'', ht, hnt, hmono⟩ := Shared.place_sound tbl f' hf' lab cs hcs
  dsimp only at hdec
  have hij : i < i + (nodeBits 0 l).length := by omega
  generalize i + (nodeBits 0 l).length = j at hdec hj hij ⊢
  have hn'' : ∀ fr ∈ S', ∀ c ∈ fr.done, Shared.Named f'' (tbl.place lab cs).2.size c :=
    fun fr h c hc ↦ hmono c (hn' fr h c hc)
  rcases S' with _ | ⟨fr, rest⟩
  · rw [← hC, show close (frames []) (node lab (cs.map (·.2))) =
      Sum.inl ([], node lab (cs.map (·.2))) by rw [close, frames, List.map_nil, List.length_nil,
        Nat.fold_zero]] at hdec
    rcases hd : b.toList.drop j with _ | ⟨x, xs⟩
    · have := congrArg List.length hd
      simp only [List.length_drop, Buf.toList, List.length_map, List.length_range,
        List.length_nil] at this
      rw [hd] at hdec
      change (if j = b.nbits then some _ else none) = decode b
      simp only [show j = b.nbits by omega, ↓reduceIte, ht]
      exact hdec
    · have : j ≠ b.nbits := by
        intro h
        rw [h, List.drop_eq_nil_of_le (by simp [Buf.toList])] at hd
        cases hd
      rw [hd, List.foldl_cons] at hdec
      change (if j = b.nbits then some _ else none) = decode b
      simp only [this, ↓reduceIte]
      rw [← hdec]
      change none = out (xs.foldl stepBit ⟨.fail, _, _, _, _⟩)
      rw [foldl_fail]
      rfl
  have hfr := hrem' fr List.mem_cons_self
  by_cases h1 : fr.remaining = 1
  · simp only [h1, ↓reduceIte]
    refine ⟨⟨rfl, fun fr' h ↦ hrem' fr' (List.mem_cons_of_mem _ h),
      ⟨f'', ⟨hs'', fun fr' h ↦ hn'' fr' (List.mem_cons_of_mem _ h)⟩, ?_⟩, ?_, ?_⟩,
      by dsimp only; simp⟩
    · simp only [List.mem_reverse, List.mem_cons]
      rintro c (rfl | hc)
      · exact hnt
      · exact hn'' fr List.mem_cons_self c hc
    · rw [← hC]
      simp only [frames, List.map_cons, close_cons, h1, ↓reduceIte, List.map_reverse, ht]
    · rw [← hp]
      simp [pend, h1]
  · simp only [h1, ↓reduceIte]
    refine ⟨⟨rfl, hj, fun fr' h ↦ ?_, ⟨f'', hs'', fun fr' h ↦ ?_⟩, 0, ?_⟩, by dsimp only; omega⟩
    · rcases List.mem_cons.1 h with rfl | h
      · dsimp only; omega
      · exact hrem' fr' (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.1 h with rfl | h
      · simp only [List.mem_cons]
        rintro c (rfl | hc)
        · exact hnt
        · exact hn'' _ List.mem_cons_self c hc
      · exact hn'' fr' (List.mem_cons_of_mem _ h)
    · rw [← hdec, ← hC]
      simp only [frames, List.map_cons, close_cons, h1, ↓reduceIte, ht, complete]
      congr 3
      rw [← hp]
      simp only [pend, List.map_cons, List.sum_cons]
      omega

end Geb.Packed

namespace Geb.Kernel

theorem bytesNat_lt : ∀ bs : List UInt8, bytesNat bs < 256 ^ bs.length
  | [] => by decide
  | x :: bs => by
    have := bytesNat_lt bs
    have := x.toNat_lt
    simp only [bytesNat, List.foldr_cons, List.length_cons, pow_succ] at *
    omega

/-- The image reader sharing equal subtrees reads every image as the image reader does. -/
theorem readImageShared_eq (img : ByteArray) : readImageShared img = readImage img := by
  unfold readImageShared readImage readImageBody
  rcases imageBody img with _ | bs
  · rfl
  simp only [Option.bind_some, readImageBodyWith]
  split_ifs
  · refine Packed.decodeShared_eq _ (lt_of_lt_of_le (bytesNat_lt _) ?_)
    calc 256 ^ (bs.take 8).length ≤ 256 ^ 8 :=
          Nat.pow_le_pow_right (by decide) (by simp)
      _ = 2 ^ 64 := by norm_num
  · rfl

end Geb.Kernel
end
