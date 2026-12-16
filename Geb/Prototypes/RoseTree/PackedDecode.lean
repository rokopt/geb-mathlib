/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import Geb.Prototypes.RoseTree.PackedBits

set_option doc.verso true

/-!
# The streaming reader reads a tree's bits

The streaming reader of {name}`Geb.Packed.run`, applied bit by bit through
{name}`Geb.Packed.stepBit`, reads the bits {name}`Geb.Packed.treeBits` of a tree back to the
tree. The proof follows the reader through a node: the unary arity, the delta code's zeros,
its two fixed-width fields and the label's payload, each a run of steps whose effect on the
reader's state is stated once ({lit}`ones_run`, {lit}`zeros_run`, {lit}`size_field`,
{lit}`len_field`, {lit}`payload_field`), then through the children by recursion on the tree.

## Main definitions

* {lit}`complete` — the reader's state after a tree completes, by the result of closing the
  open frames with it.
* {lit}`Run` — the reader through a tree's bits, from the beginning of a node, ends where the
  tree completes.

## Main statements

* {lit}`header_run` — the reader through one node's header.
* {lit}`tree_run` — every tree satisfies {lit}`Run`.
* {lit}`foldl_treeBits` — from the initial state, the reader of a tree's bits ends done, with
  the tree as its result.

## Tags

serialization, decoder, streaming reader, retraction
-/

@[expose] public section

namespace Geb.Packed

open Geb.RoseTree (node)

theorem settleOnce_finishNode (st : St) (l : ℕ) :
    settleOnce (finishNode st l) = finishNode st l := by
  unfold finishNode
  split_ifs
  · split <;> rfl
  · rfl

theorem settleOnce_size_succ (n acc top p S ar r) :
    settleOnce ⟨.size (n + 1) acc top, p, S, ar, r⟩ = ⟨.size (n + 1) acc top, p, S, ar, r⟩ := rfl
theorem settleOnce_len_succ (n acc top p S ar r) :
    settleOnce ⟨.len (n + 1) acc top, p, S, ar, r⟩ = ⟨.len (n + 1) acc top, p, S, ar, r⟩ := rfl
theorem settleOnce_payload_succ (n taken acc p S ar r) :
    settleOnce ⟨.payload (n + 1) taken acc, p, S, ar, r⟩ =
      ⟨.payload (n + 1) taken acc, p, S, ar, r⟩ := rfl

theorem settle_size_succ (n acc top p S ar r) :
    settle ⟨.size (n + 1) acc top, p, S, ar, r⟩ = ⟨.size (n + 1) acc top, p, S, ar, r⟩ := rfl
theorem settle_len_succ (n acc top p S ar r) :
    settle ⟨.len (n + 1) acc top, p, S, ar, r⟩ = ⟨.len (n + 1) acc top, p, S, ar, r⟩ := rfl
theorem settle_payload_succ (n taken acc p S ar r) :
    settle ⟨.payload (n + 1) taken acc, p, S, ar, r⟩ =
      ⟨.payload (n + 1) taken acc, p, S, ar, r⟩ := rfl

theorem settle_payload_zero (taken acc p S ar r) :
    settle ⟨.payload 0 taken acc, p, S, ar, r⟩ =
      finishNode ⟨.payload 0 taken acc, p, S, ar, r⟩ (acc + (1 <<< taken) - 1) := by
  simp only [settle]
  rw [show settleOnce ⟨.payload 0 taken acc, p, S, ar, r⟩ =
    finishNode ⟨.payload 0 taken acc, p, S, ar, r⟩ (acc + (1 <<< taken) - 1) from rfl,
    settleOnce_finishNode, settleOnce_finishNode]

theorem settle_len_zero (acc top p S ar r) :
    settle ⟨.len 0 acc top, p, S, ar, r⟩ = settle ⟨.payload (acc + top - 1) 0 0, p, S, ar, r⟩ := by
  rcases Nat.eq_zero_or_eq_succ_pred (acc + top - 1) with h | h
  · rw [h, settle_payload_zero]
    simp only [settle]
    rw [show settleOnce ⟨.len 0 acc top, p, S, ar, r⟩ = ⟨.payload (acc + top - 1) 0 0, p, S, ar, r⟩
      from rfl, h]
    rw [show settleOnce ⟨.payload 0 0 0, p, S, ar, r⟩ =
      finishNode ⟨.payload 0 0 0, p, S, ar, r⟩ (0 + (1 <<< 0) - 1) from rfl,
      settleOnce_finishNode]
  · rw [h, settle_payload_succ]
    simp only [settle]
    rw [show settleOnce ⟨.len 0 acc top, p, S, ar, r⟩ = ⟨.payload (acc + top - 1) 0 0, p, S, ar, r⟩
      from rfl, h]
    rfl

theorem settle_size_zero (acc top p S ar r) :
    settle ⟨.size 0 acc top, p, S, ar, r⟩ =
      settle ⟨.len (acc + top - 1) 0 (1 <<< (acc + top - 1)), p, S, ar, r⟩ := by
  rcases Nat.eq_zero_or_eq_succ_pred (acc + top - 1) with h | h
  · rw [h, settle_len_zero]
    simp only [settle]
    rw [show settleOnce ⟨.size 0 acc top, p, S, ar, r⟩ =
      ⟨.len (acc + top - 1) 0 (1 <<< (acc + top - 1)), p, S, ar, r⟩ from rfl, h]
    rcases Nat.eq_zero_or_eq_succ_pred (0 + (1 <<< 0) - 1) with h' | h'
    · rw [show settleOnce ⟨.len 0 0 (1 <<< 0), p, S, ar, r⟩ =
        ⟨.payload (0 + (1 <<< 0) - 1) 0 0, p, S, ar, r⟩ from rfl, h']
      rw [show settleOnce ⟨.payload 0 0 0, p, S, ar, r⟩ =
        finishNode ⟨.payload 0 0 0, p, S, ar, r⟩ (0 + (1 <<< 0) - 1) from rfl,
        settleOnce_finishNode, settleOnce_finishNode]
    · simp at h'
  · rw [h, settle_len_succ]
    simp only [settle]
    rw [show settleOnce ⟨.size 0 acc top, p, S, ar, r⟩ =
      ⟨.len (acc + top - 1) 0 (1 <<< (acc + top - 1)), p, S, ar, r⟩ from rfl, h]
    rfl

theorem ones_run (p S ar r) (rest : List Bool) : ∀ k j,
    (List.replicate k true ++ rest).foldl stepBit ⟨.arity j, p, S, ar, r⟩ =
      rest.foldl stepBit ⟨.arity (j + k), p, S, ar, r⟩ := by
  intro k
  refine Nat.rec (fun j ↦ rfl) (fun k ih j ↦ ?_) k
  rw [List.replicate_succ, List.cons_append, List.foldl_cons, show stepBit ⟨.arity j, p, S, ar, r⟩
    true = ⟨.arity (j + 1), p, S, ar, r⟩ from rfl, ih, Nat.add_assoc, Nat.add_comm 1 k]

theorem zeros_run (p S ar r) (rest : List Bool) : ∀ z j,
    (List.replicate z false ++ rest).foldl stepBit ⟨.zeros j, p, S, ar, r⟩ =
      rest.foldl stepBit ⟨.zeros (j + z), p, S, ar, r⟩ := by
  intro z
  refine Nat.rec (fun j ↦ rfl) (fun z ih j ↦ ?_) z
  rw [List.replicate_succ, List.cons_append, List.foldl_cons, show stepBit ⟨.zeros j, p, S, ar, r⟩
    false = ⟨.zeros (j + 1), p, S, ar, r⟩ from rfl, ih, Nat.add_assoc, Nat.add_comm 1 z]

theorem lowBits_succ_reverse (v w : ℕ) :
    (lowBits v (w + 1)).reverse = v.testBit w :: (lowBits v w).reverse := by
  rw [lowBits, List.range_succ, List.map_append, List.reverse_append]
  rfl

theorem lowBits_succ_cons (v L : ℕ) : lowBits v (L + 1) = v.testBit 0 :: lowBits (v / 2) L := by
  rw [Nat.add_comm, lowBits_append]
  simp [lowBits]

theorem toNat_testBit_zero (v : ℕ) : (v.testBit 0).toNat = v % 2 := by
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]

theorem mod_two_pow_succ (v w : ℕ) : v % 2 ^ (w + 1) = v % 2 ^ w + 2 ^ w * (v / 2 ^ w % 2) := by
  rw [pow_succ]; exact mod_mul_of_pos _ _ _ (Nat.two_pow_pos _) (by decide)

theorem size_field (top p S ar r) (rest : List Bool) : ∀ w acc v,
    ((lowBits v w).reverse ++ rest).foldl stepBit (settle ⟨.size w acc top, p, S, ar, r⟩) =
      rest.foldl stepBit (settle ⟨.size 0 (acc * 2 ^ w + v % 2 ^ w) top, p, S, ar, r⟩) := by
  intro w
  refine Nat.rec (fun acc v ↦ by simp [lowBits, Nat.mod_one]) (fun w ih acc v ↦ ?_) w
  rw [settle_size_succ, lowBits_succ_reverse, List.cons_append, List.foldl_cons,
    show stepBit ⟨.size (w + 1) acc top, p, S, ar, r⟩ (v.testBit w) =
      settle ⟨.size w (2 * acc + (v.testBit w).toNat) top, p, S, ar, r⟩ from rfl, ih,
    show v.testBit w = (v / 2 ^ w).testBit 0 by rw [Nat.testBit_div_two_pow, Nat.zero_add],
    toNat_testBit_zero, mod_two_pow_succ, pow_succ]
  congr 4
  ring

theorem len_field (top p S ar r) (rest : List Bool) : ∀ w acc v,
    ((lowBits v w).reverse ++ rest).foldl stepBit (settle ⟨.len w acc top, p, S, ar, r⟩) =
      rest.foldl stepBit (settle ⟨.len 0 (acc * 2 ^ w + v % 2 ^ w) top, p, S, ar, r⟩) := by
  intro w
  refine Nat.rec (fun acc v ↦ by simp [lowBits, Nat.mod_one]) (fun w ih acc v ↦ ?_) w
  rw [settle_len_succ, lowBits_succ_reverse, List.cons_append, List.foldl_cons,
    show stepBit ⟨.len (w + 1) acc top, p, S, ar, r⟩ (v.testBit w) =
      settle ⟨.len w (2 * acc + (v.testBit w).toNat) top, p, S, ar, r⟩ from rfl, ih,
    show v.testBit w = (v / 2 ^ w).testBit 0 by rw [Nat.testBit_div_two_pow, Nat.zero_add],
    toNat_testBit_zero, mod_two_pow_succ, pow_succ]
  congr 4
  ring

theorem payload_field (p S ar r) (rest : List Bool) : ∀ L taken acc v, acc < 2 ^ taken →
    ((lowBits v L) ++ rest).foldl stepBit (settle ⟨.payload L taken acc, p, S, ar, r⟩) =
      rest.foldl stepBit
        (settle ⟨.payload 0 (taken + L) (acc + 2 ^ taken * (v % 2 ^ L)), p, S, ar, r⟩) := by
  intro L
  refine Nat.rec (fun taken acc v _ ↦ by simp [lowBits, Nat.mod_one])
    (fun L ih taken acc v hacc ↦ ?_) L
  have hor : acc ||| (v.testBit 0).toNat <<< taken = acc + 2 ^ taken * (v % 2) := by
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hacc, Nat.shiftLeft_eq, toNat_testBit_zero]
    ring
  have hlt : acc + 2 ^ taken * (v % 2) < 2 ^ (taken + 1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left (2 ^ taken)
      (show v % 2 ≤ 1 from Nat.le_of_lt_succ (Nat.mod_lt v Nat.two_pos))
    rw [Nat.mul_one] at this
    omega
  rw [settle_payload_succ, lowBits_succ_cons, List.cons_append, List.foldl_cons,
    show stepBit ⟨.payload (L + 1) taken acc, p, S, ar, r⟩ (v.testBit 0) =
      settle ⟨.payload L (taken + 1) (acc ||| (v.testBit 0).toNat <<< taken), p, S, ar, r⟩
      from rfl, hor, ih _ _ _ hlt, show v % 2 ^ (L + 1) = v % 2 + 2 * (v / 2 % 2 ^ L) by
      rw [pow_succ']; exact mod_mul_of_pos _ _ _ (by decide) (Nat.two_pow_pos _), pow_succ]
  congr 4
  · omega
  · ring

/-- A number below its leading one, with its leading one added back, is the number. -/
theorem mod_log2_add (x : ℕ) (hx : x ≠ 0) : x % 2 ^ x.log2 + 2 ^ x.log2 = x := by
  have h1 := Nat.log2_self_le hx
  have h2 : x < 2 ^ x.log2 * 2 := by rw [← pow_succ]; exact Nat.lt_log2_self
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The reader through one node's header: the arity, the delta-coded length and the label,
ending at the node's completion. -/
theorem header_run (p S ar r) (rest : List Bool) (hp : p ≠ 0) (k a : ℕ) :
    (nodeBits k a ++ rest).foldl stepBit ⟨.arity 0, p, S, ar, r⟩ =
      rest.foldl stepBit (finishNode ⟨.payload 0 (a + 1).log2 ((a + 1) % 2 ^ (a + 1).log2),
        p - 1 + k, S, k, r⟩ a) := by
  set n := (a + 1).log2 with hn
  set m := n + 1 with hm
  set s := m.log2 + 1 with hs
  set z := s.log2 with hz
  have hs1 : s - 1 = m.log2 := by omega
  rw [nodeBits, List.append_assoc, ones_run, Nat.zero_add, List.cons_append, List.foldl_cons]
  rw [show stepBit ⟨.arity k, p, S, ar, r⟩ false = ⟨.zeros 0, p - 1 + k, S, k, r⟩ by
    simp [stepBit, hp]; rfl]
  rw [natBits, ← hn, ← hm, show (n + 1).log2.succ = s from rfl, ← hz]
  simp only [List.append_assoc, List.cons_append]
  rw [zeros_run, Nat.zero_add, List.foldl_cons,
    show stepBit ⟨.zeros z, p - 1 + k, S, k, r⟩ true =
      settle ⟨.size z 0 (1 <<< z), p - 1 + k, S, k, r⟩ from rfl,
    size_field, settle_size_zero, Nat.zero_mul, Nat.zero_add, Nat.shiftLeft_eq, Nat.one_mul,
    hz, mod_log2_add s (by omega), hs1, len_field, settle_len_zero,
    Nat.zero_mul, Nat.zero_add, Nat.shiftLeft_eq, Nat.one_mul, mod_log2_add m (by omega),
    show m - 1 = n by omega, labelBits, ← hn, payload_field _ _ _ _ _ _ _ _ _ (by decide),
    settle_payload_zero, Nat.zero_add, Nat.zero_add, pow_zero, Nat.one_mul, Nat.shiftLeft_eq,
    Nat.one_mul, hn, mod_log2_add (a + 1) (by omega), Nat.add_sub_cancel]

/-- The state after a tree completes, by the result of closing frames with it, as
{name}`finishNode` writes it. -/
def complete (st : St) (c : Sum (List Frame × Geb.RoseTree ℕ) (List Frame)) : St :=
  match c with
  | Sum.inl ([], t) => { st with mode := .done, stack := [], result := some t }
  | Sum.inl (stack, _) => { st with mode := .fail, stack := stack }
  | Sum.inr stack => { st with mode := .arity 0, stack := stack }

theorem complete_congr (m m' : Mode) (q : ℕ) (S S' : List Frame) (ar : ℕ)
    (r : Option (Geb.RoseTree ℕ)) (c : Sum (List Frame × Geb.RoseTree ℕ) (List Frame)) :
    complete ⟨m, q, S, ar, r⟩ c = complete ⟨m', q, S', ar, r⟩ c := by
  rcases c with ⟨_ | _, _⟩ | _ <;> rfl

theorem finishNode_leaf (st : St) (l : ℕ) (h : st.arity = 0) :
    finishNode st l = complete st (close st.stack (node l [])) := by
  unfold finishNode complete
  simp only [h, ↓reduceIte]
  generalize close st.stack (node l []) = c
  rcases c with ⟨_ | _, _⟩ | _ <;> rfl

theorem finishNode_inner (st : St) (l : ℕ) (h : st.arity ≠ 0) :
    finishNode st l = { st with mode := .arity 0, stack := ⟨l, st.arity, []⟩ :: st.stack } := by
  simp [finishNode, h]

theorem fold_const {β : Type} (g : β → β) : ∀ n (x : β),
    Nat.fold n (fun _ _ y ↦ g y) x = g^[n] x := by
  intro n
  refine Nat.rec (fun _ ↦ by rw [Nat.fold_zero]; rfl) (fun n ih x ↦ ?_) n
  rw [Nat.fold_succ, ih, Function.iterate_succ_apply']

theorem closeStep_iterate_inr : ∀ n (S : List Frame),
    closeStep^[n] (Sum.inr S) = Sum.inr S := by
  intro n
  refine Nat.rec (fun _ ↦ rfl) (fun n ih S ↦ ?_) n
  rw [Function.iterate_succ_apply]
  exact ih S

theorem close_cons (F : Frame) (S : List Frame) (t : Geb.RoseTree ℕ) :
    close (F :: S) t = if F.remaining = 1 then close S (node F.label (t :: F.done).reverse)
      else Sum.inr ({ F with remaining := F.remaining - 1, done := t :: F.done } :: S) := by
  unfold close
  rw [fold_const, fold_const, List.length_cons, Function.iterate_succ_apply]
  simp only [closeStep]
  split_ifs
  · rfl
  · exact closeStep_iterate_inr _ _

/-- The reader through a tree's bits, from the beginning of a node, ends where the tree
completes. -/
def Run (t : Geb.RoseTree ℕ) : Prop :=
  ∀ (p : ℕ) (S : List Frame) (ar : ℕ) (r : Option (Geb.RoseTree ℕ)) (rest : List Bool), p ≠ 0 →
    (treeBits t ++ rest).foldl stepBit ⟨.arity 0, p, S, ar, r⟩ =
      rest.foldl stepBit (complete ⟨.arity 0, p - 1, S, 0, r⟩ (close S t))

/-- The reader through the children of a node whose frame is open. -/
theorem children_run (a : ℕ) (S : List Frame) (r : Option (Geb.RoseTree ℕ)) :
    ∀ (cs : List (Geb.RoseTree ℕ)) (c : Geb.RoseTree ℕ), (∀ c' ∈ c :: cs, Run c') →
    ∀ (q : ℕ) (done : List (Geb.RoseTree ℕ)) (ar : ℕ) (rest : List Bool),
    (((c :: cs).map treeBits).flatten ++ rest).foldl stepBit
        ⟨.arity 0, q + (cs.length + 1), ⟨a, cs.length + 1, done⟩ :: S, ar, r⟩ =
      rest.foldl stepBit (complete ⟨.arity 0, q, S, 0, r⟩
        (close S (node a (done.reverse ++ c :: cs)))) := by
  intro cs
  refine List.rec (fun c h q done ar rest ↦ ?_) (fun c' cs ih c h q done ar rest ↦ ?_) cs
  · rw [List.map_singleton, List.flatten_singleton, h c List.mem_cons_self _ _ _ _ _ (by omega),
      close_cons]
    simp only [↓reduceIte, List.length_nil, Nat.zero_add, Nat.add_sub_cancel, List.reverse_cons]
    exact congrArg (fun st ↦ rest.foldl stepBit st) (complete_congr _ _ _ _ _ _ _ _)
  · rw [List.map_cons, List.flatten_cons, List.append_assoc,
      h c List.mem_cons_self _ _ _ _ _ (by omega), close_cons]
    simp only [List.length_cons, show ¬ (cs.length + 1 + 1 = 1) by omega, ↓reduceIte,
      Nat.add_sub_cancel]
    have := ih c' (fun c'' hc'' ↦ h c'' (List.mem_cons_of_mem _ hc'')) q (c :: done) 0 rest
    rw [show q + (cs.length + 1 + 1) - 1 = q + (cs.length + 1) by omega]
    convert this using 2
    · rfl
    · simp

/-- The reader through a tree's bits ends where the tree completes, for every tree. -/
theorem tree_run : ∀ t : Geb.RoseTree ℕ, Run t := by
  refine Geb.RoseTree.ind fun a cs ih p S ar r rest hp ↦ ?_
  rw [treeBits_node, List.append_assoc, header_run _ _ _ _ _ hp]
  rcases cs with _ | ⟨c, cs⟩
  · rw [finishNode_leaf _ _ rfl, List.map_nil, List.flatten_nil, List.nil_append]
    simp only [List.length_nil, Nat.add_zero]
    congr 1
  · rw [finishNode_inner _ _ (by simp)]
    have := children_run a S r cs c ih (p - 1) [] (cs.length + 1) rest
    simpa using this

/-- The reader, bit by bit, reads a tree's bits back to the tree. -/
theorem foldl_treeBits (t : Geb.RoseTree ℕ) :
    (treeBits t).foldl stepBit St.init = ⟨.done, 0, [], 0, some t⟩ := by
  have := tree_run t 1 [] 0 none [] one_ne_zero
  rw [List.append_nil] at this
  rw [St.init, this, List.foldl_nil,
    show close [] t = Sum.inl ([], t) by rw [close, List.length_nil, Nat.fold_zero]]
  rfl

end Geb.Packed

end
