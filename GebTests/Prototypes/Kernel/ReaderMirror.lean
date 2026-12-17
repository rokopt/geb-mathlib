/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import Batteries.Data.Char
public import GebTests.Prototypes.Kernel.ExpandMirror

set_option doc.verso true

/-!
# The reader written in Geb

The reader of the authoring profile written in Geb, {lit}`bootstrap/reader.geb`, in the Lean the
bootstrap compiler emits ({lit}`GebBoot`), agrees with {name}`Geb.Kernel.readSExps` on every
text. Each step of its lexer carries the image of the state of
{name}`Geb.Kernel.Document.lexStep` to the image of the state after it, the image leaving out
comments and the empty lines Lean's lexer records and writing a hole as its form; each token its
parser reads carries the image of the stack of {name}`Geb.Kernel.Document.readStep` to the image
of the stack after it. Every S-expression the reader reads is in the domain
{name}`GebTests.Prototypes.Kernel.ModulesMirror.Plain`, so the reader followed by the
elaboration of modules agrees with Lean's on every text.

## Main definitions

* {lit}`img` — the state of the lexer written in Geb that a state of Lean's lexer denotes.
* {lit}`LexInv` — the facts about a state of Lean's lexer on which the agreement of a step rests.
* {lit}`parseImg` — the state of the parser written in Geb that a stack of Lean's reader denotes.

## Main statements

* {lit}`lexStep_eq` — the lexer's step written in Geb is Lean's, on the image.
* {lit}`tokenize_eq` — the lexer written in Geb is {name}`Geb.Kernel.Document.lex`, encoded.
* {lit}`readSExps_eq` — the reader written in Geb is {name}`Geb.Kernel.readSExps`, encoded.
* {lit}`readSExps_plain` — the S-expressions the reader reads are in the domain
  {name}`GebTests.Prototypes.Kernel.ModulesMirror.Plain`.
* {lit}`readExpand_eq` — the reader followed by the elaboration of modules is Lean's, encoded.

## Tags

reader, lexer, parser, agreement, mirror
-/

@[expose] public section

namespace GebTests.Prototypes.Kernel.ReaderMirror

open Geb Geb.Kernel Document GebTests.Prototypes.Kernel.ModulesMirror
open GebTests.Prototypes.Kernel.ExpandMirror (expandModules_eq)
open Geb.Kernel.ModulesTests (sexpTree)
open Geb.FreeTopos.Internal.Encode (encOpt)
open scoped FinEnum

/-! ## Characters -/

/-- The leaves of a list of characters' code points, as the reader written in Geb reads text. -/
def encChars (cs : List Char) : List Tree := cs.map fun c ↦ leaf c.toNat

theorem beq_nat (a b : ℕ) : (a == b) = decide (a = b) := by
  cases h : decide (a = b)
  · exact Bool.eq_false_iff.mpr fun h' ↦
      Bool.false_ne_true (h ▸ decide_eq_true (Nat.eq_of_beq_eq_true h'))
  · rw [of_decide_eq_true h]
    exact Nat.beq_refl b

theorem beq_char (c d : Char) : (c == d) = (c.toNat == d.toNat) := by
  rw [beq_nat]
  exact decide_eq_decide.mpr Char.toNat_inj.symm

/-- A test of the equality of two leaves written in Geb. -/
theorem ite_eq_leaf {α : Type} (a b : ℕ) (x y : α) :
    (if (Const.eq (leaf a) (leaf b)).label ≠ 0 then x else y) = if (a == b) = true then x else y :=
  ite_ofBool (a == b) x y

/-- A test of the order of two leaves written in Geb. -/
theorem ite_lt_leaf {α : Type} (a b : ℕ) (x y : α) :
    (if (Const.lt (leaf a) (leaf b)).label ≠ 0 then x else y) =
      if decide (a < b) = true then x else y :=
  ite_ofBool (decide (a < b)) x y

/-- A disjunction written in Geb as a conditional. -/
theorem ite_or (a b : Bool) : (if a = true then leaf 1 else ofBool b) = ofBool (a || b) := by
  cases a <;> rfl

/-- A conjunction written in Geb as a conditional. -/
theorem ite_and (a b : Bool) : (if a = true then leaf 0 else ofBool b) = ofBool (!a && b) := by
  cases a <;> rfl

theorem isSpace_eq (c : Char) :
    GebBoot.«Reader.isSpace» (leaf c.toNat) = ofBool (isSpace c) := by
  unfold GebBoot.«Reader.isSpace»
  repeat rw [ite_eq_leaf]
  rw [eq_ofBool]
  repeat rw [ite_or]
  simp only [isSpace, beq_char, Bool.or_assoc]
  rfl

theorem inRange_eq (n lo hi : ℕ) :
    GebBoot.«Reader.inRange» (leaf n) (leaf lo) (leaf hi) =
      ofBool (decide (lo ≤ n) && decide (n ≤ hi)) := by
  unfold GebBoot.«Reader.inRange»
  rw [ite_lt_leaf]
  change (if _ then leaf 0 else ofBool (decide (n < hi + 1))) = _
  by_cases h1 : n < lo
  · rw [decide_eq_true h1, decide_eq_false (Nat.not_le.mpr h1)]
    rfl
  · rw [decide_eq_false h1, decide_eq_true (Nat.not_lt.mp h1)]
    by_cases h2 : n ≤ hi
    · rw [decide_eq_true h2, decide_eq_true (Nat.lt_succ_of_le h2)]
      rfl
    · rw [decide_eq_false h2, decide_eq_false fun h ↦ h2 (Nat.le_of_lt_succ h)]
      rfl

theorem isDigit_eq (c : Char) : GebBoot.«Reader.isDigit» (leaf c.toNat) = ofBool (isDigit c) :=
  inRange_eq _ _ _

theorem isTokenStart_eq (c : Char) :
    GebBoot.«Reader.isTokenStart» (leaf c.toNat) = ofBool (isTokenStart c) := by
  unfold GebBoot.«Reader.isTokenStart»
  rw [inRange_eq, ite_ofBool, inRange_eq, ite_ofBool]
  repeat rw [ite_eq_leaf]
  rw [eq_ofBool]
  repeat rw [ite_or]
  simp only [isTokenStart, beq_char, Bool.or_assoc]
  rfl

theorem isTokenChar_eq (c : Char) :
    GebBoot.«Reader.isTokenChar» (leaf c.toNat) = ofBool (isTokenChar c) := by
  unfold GebBoot.«Reader.isTokenChar»
  rw [isTokenStart_eq, ite_ofBool, isDigit_eq, ite_or]
  rfl

/-- An optional number written in Geb. -/
def encNat (o : Option ℕ) : Tree := encOpt (o.map leaf)

theorem hexVal_eq (c : Char) :
    GebBoot.«Reader.hexVal» (leaf c.toNat) = encNat (hexVal c) := by
  unfold GebBoot.«Reader.hexVal»
  rw [isDigit_eq, ite_ofBool, inRange_eq, ite_ofBool, inRange_eq, ite_ofBool]
  simp only [hexVal, encNat, apply_ite (fun o : Option ℕ ↦ encOpt (o.map leaf))]
  rfl

theorem escChar_eq (c : Char) :
    GebBoot.«Reader.escChar» (leaf c.toNat) = encOpt ((escChar c).map fun d ↦ leaf d.toNat) := by
  unfold GebBoot.«Reader.escChar»
  repeat rw [ite_eq_leaf]
  simp only [escChar, beq_char, Bool.or_eq_true, _root_.ite_or,
    apply_ite (fun o : Option Char ↦ encOpt (o.map fun d ↦ leaf d.toNat))]
  rfl

theorem base64Val_eq (c : Char) :
    GebBoot.«Reader.base64Val» (leaf c.toNat) = encNat (base64Val c) := by
  unfold GebBoot.«Reader.base64Val»
  rw [inRange_eq, ite_ofBool, inRange_eq, ite_ofBool, isDigit_eq, ite_ofBool]
  repeat rw [ite_eq_leaf]
  simp only [base64Val, encNat, beq_char, apply_ite (fun o : Option ℕ ↦ encOpt (o.map leaf))]
  rfl

/-- The characters a quoted string holds as they are: {name}`Geb.Kernel.Document.isPlain`, and
the carriage return. -/
theorem isPlainIn_eq (c : Char) :
    GebBoot.«Reader.isPlainIn» (leaf c.toNat) = ofBool (isPlain c || c == '\r') := by
  unfold GebBoot.«Reader.isPlainIn»
  rw [inRange_eq, ite_ofBool]
  repeat rw [ite_eq_leaf]
  rw [lt_ofBool]
  simp only [isPlain, bne, beq_char]
  generalize c.toNat = n
  change _ = ofBool ((decide (32 ≤ n) && decide (n ≤ 126) && !(n == 34) && !(n == 92)) ||
    (n == 10) || decide (128 ≤ n) || (n == 13))
  rw [beq_nat n 34, beq_nat n 92, beq_nat n 10, beq_nat n 13]
  by_cases h1 : 32 ≤ n
  · by_cases h2 : n ≤ 126
    · rw [decide_eq_true h1, decide_eq_true h2, decide_eq_false (show n ≠ 10 by omega),
        decide_eq_false (show n ≠ 13 by omega), decide_eq_false (show ¬128 ≤ n by omega)]
      by_cases h3 : n = 34
      · rw [decide_eq_true h3]
        rfl
      · rw [decide_eq_false h3]
        by_cases h4 : n = 92
        · rw [decide_eq_true h4]
          rfl
        · rw [decide_eq_false h4]
          rfl
    · rw [decide_eq_true h1, decide_eq_false h2, decide_eq_false (show n ≠ 10 by omega),
        decide_eq_false (show n ≠ 13 by omega), Bool.or_false]
      rfl
  · rw [decide_eq_false h1, decide_eq_false (show ¬128 ≤ n by omega),
      show decide (127 < n) = false from decide_eq_false (by omega)]
    by_cases h3 : n = 10
    · rw [decide_eq_true h3]
      rfl
    · rw [decide_eq_false h3]
      by_cases h4 : n = 13
      · rw [decide_eq_true h4]
        rfl
      · rw [decide_eq_false h4]
        rfl

/-! ## The lexer's state -/

/-- The trees of a token, in the order the lexer written in Geb writes them: a comment is left
out, and a hole is written as its form, {lit}`(hole name)`. -/
def encTok : Tok → List Tree
  | .lp _ => [leaf 1]
  | .rp => [leaf 2]
  | .atom _ s => [Const.node (leaf 3) (encChars s)]
  | .comment _ _ => []
  | .hole _ s => [leaf 1, Const.node (leaf 3) (encChars kwHole), Const.node (leaf 3) (encChars s),
      leaf 2]

/-- The trees of tokens read, the latest first, as the lexer written in Geb holds them. -/
def encToksRev (ts : List Tok) : List Tree := ts.flatMap fun t ↦ (encTok t).reverse

/-- What the lexer written in Geb is reading, the tree of a mode. -/
def encMode : Mode → Tree
  | .idle => leaf 0
  | .bare => leaf 1
  | .numeral => leaf 2
  | .hole => leaf 3
  | .comment => leaf 4
  | .str w => Const.node (leaf 5) [encNat w]
  | .esc w => Const.node (leaf 6) [encNat w]
  | .escCR w => Const.node (leaf 7) [encNat w]
  | .escLF w => Const.node (leaf 8) [encNat w]
  | .hex n v w => Const.node (leaf 9) [encNat w, leaf n, leaf v]
  | .oct n v w => Const.node (leaf 10) [encNat w, leaf n, leaf v]
  | .verbatim n => Const.node (leaf 12) [leaf n]
  | .hexAtom w => Const.node (leaf 13) [encNat w]
  | .base64 w => Const.node (leaf 14) [encNat w]

/-- The characters of the token being read, as the lexer written in Geb holds them: none in a
comment, whose characters it does not keep. -/
def encCur : Mode → List Char → List Tree
  | .comment, _ => []
  | _, cur => encChars cur

/-- The state of the lexer written in Geb that a state of {name}`Geb.Kernel.Document.lexStep`
denotes. -/
def img (s : LexState) : List Tree × List Tree × Tree :=
  if s.ok then (encToksRev s.toks, encCur s.mode s.cur, encMode s.mode)
  else GebBoot.«Reader.lexFail»

theorem idleStep_eq (toks : List Tok) (n : ℕ) (c : Char) :
    GebBoot.«Reader.idleStep» (encToksRev toks) (leaf c.toNat) = img (idleStep toks n c) := by
  unfold GebBoot.«Reader.idleStep»
  repeat rw [ite_eq_leaf]
  rw [isSpace_eq, ite_ofBool, isDigit_eq, ite_ofBool, isTokenStart_eq, ite_ofBool]
  simp only [idleStep, beq_char, apply_ite img]
  rfl

theorem encChars_reverse (cs : List Char) : (encChars cs).reverse = encChars cs.reverse :=
  (List.map_reverse ..).symm

theorem endAtom_eq (toks : List Tok) (g : Bool) (want : Option ℕ) (bs : List Char) :
    GebBoot.«Reader.endAtom» (encToksRev toks) (encNat want) (encChars bs) =
      img (endAtom toks g want bs) := by
  cases want with
  | none => rfl
  | some k =>
    unfold GebBoot.«Reader.endAtom»
    change (if (if (ofBool true).label ≠ 0 then
      Const.eq (leaf k) (GebBoot.«Prelude.length» (encChars bs)) else leaf 1).label ≠ 0 then _
      else _) = _
    rw [ite_ofBool, SerializeMirror.length_eq, eq_ofBool]
    simp only [ite_true, ite_ofBool, endAtom, Option.all_some, encChars, List.length_map,
      apply_ite img]
    rfl

theorem strStep_eq (s : LexState) (hs : s.ok = true) (want : Option ℕ) (c : Char) :
    GebBoot.«Reader.strStep» (encToksRev s.toks) (encChars s.cur) (encNat want) (leaf c.toNat) =
      img (strStep s want c) := by
  unfold GebBoot.«Reader.strStep»
  repeat rw [ite_eq_leaf]
  rw [isPlainIn_eq, ite_ofBool, SerializeMirror.reverseIter_eq, encChars_reverse,
    endAtom_eq _ s.gap]
  simp only [strStep, beq_char, apply_ite img]
  simp only [img, hs]
  rfl

/-! ## Hexadecimal atoms -/

theorem hexVal_lt {c : Char} {v : ℕ} (h : hexVal c = some v) : v < 16 := by
  unfold hexVal isDigit at h
  split at h
  · rename_i h1
    cases h
    have := of_decide_eq_true (Bool.and_eq_true_iff.mp h1).2
    omega
  · split at h
    · rename_i h2
      cases h
      have := of_decide_eq_true (Bool.and_eq_true_iff.mp h2).2
      omega
    · split at h
      · rename_i h3
        cases h
        have := of_decide_eq_true (Bool.and_eq_true_iff.mp h3).2
        omega
      · cases h

theorem toNat_ofNat_lt {n : ℕ} (h : n < 256) : (Char.ofNat n).toNat = n := by
  rw [Char.toNat_ofNat]
  exact ite_eq_left_iff.mpr fun h' ↦ absurd (Or.inl (by omega)) h'

/-- One character of a hexadecimal atom read from the right, as the decoder written in Geb reads
it, onto the bytes decoded and the low digit of a byte not yet complete. -/
def hexRStep (c : Char) (o : Option (List Char × Option ℕ)) : Option (List Char × Option ℕ) :=
  o.bind fun p ↦ (hexVal c).map fun v ↦
    match p.2 with
    | some l => (Char.ofNat (16 * v + l) :: p.1, none)
    | none => (p.1, some v)

/-- The bytes of a hexadecimal atom's digits read from the right. -/
def hexR (cs : List Char) : Option (List Char × Option ℕ) := cs.foldr hexRStep (some ([], none))

/-- The state of the decoder written in Geb that a state of {lit}`hexR` denotes: a failure has
the leaf 0 first, and a low digit is below sixteen. -/
def HexRel : Option (List Char × Option ℕ) → Tree × List Tree × Tree → Prop
  | none, r => r.1 = leaf 0
  | some (bs, q), r => r = (leaf 1, encChars bs, encNat q) ∧ q.all (· < 16)

/-- The step of the decoder of hexadecimal atoms written in Geb. -/
def gebHexStep (x1 : Tree) (x2 : Tree × List Tree × Tree) : Tree × List Tree × Tree :=
  let x3 : Tree := GebBoot.«Reader.hexVal» x1
  if (if x2.1.label ≠ 0 then GebBoot.«Prelude.isSome» x3 else leaf 0).label ≠ 0 then
    if (GebBoot.«Prelude.isSome» x2.2.2).label ≠ 0 then
      (leaf 1, Const.add (Const.mul (leaf 16) (GebBoot.«Prelude.get» x3))
        (GebBoot.«Prelude.get» x2.2.2) :: x2.2.1, GebBoot.«Prelude.none»)
    else (leaf 1, x2.2.1, GebBoot.«Prelude.some» (GebBoot.«Prelude.get» x3))
  else (leaf 0, x2.2)

theorem decodeHex_geb (xs : List Tree) :
    GebBoot.«Reader.decodeHex» xs =
      if (Const.eq (Const.mod (GebBoot.«Prelude.length» xs) (leaf 2)) (leaf 0)).label ≠ 0 then
        if (Const.foldr gebHexStep (leaf 1, [], GebBoot.«Prelude.none») xs).1.label ≠ 0 then
          GebBoot.«Prelude.some»
            (Const.node (leaf 0)
              (Const.foldr gebHexStep (leaf 1, [], GebBoot.«Prelude.none») xs).2.1)
        else GebBoot.«Prelude.none»
      else GebBoot.«Prelude.none» :=
  rfl

theorem gebHexStep_rel (c : Char) {o : Option (List Char × Option ℕ)}
    {r : Tree × List Tree × Tree} (h : HexRel o r) :
    HexRel (hexRStep c o) (gebHexStep (leaf c.toNat) r) := by
  cases o with
  | none =>
    change r.1 = leaf 0 at h
    change (gebHexStep (leaf c.toNat) r).1 = leaf 0
    unfold gebHexStep
    rw [h]
    rfl
  | some p =>
    obtain ⟨bs, q⟩ := p
    obtain ⟨rfl, hq⟩ := h
    unfold gebHexStep hexRStep
    rw [hexVal_eq]
    cases hv : hexVal c with
    | none => rfl
    | some v =>
      cases q with
      | none => exact ⟨rfl, decide_eq_true (hexVal_lt hv)⟩
      | some l =>
        refine ⟨?_, rfl⟩
        have hl : l < 16 := of_decide_eq_true hq
        have hv' := hexVal_lt hv
        change (leaf 1, leaf (16 * v + l) :: encChars bs, encNat none) =
          (leaf 1, encChars (Char.ofNat (16 * v + l) :: bs), encNat none)
        simp only [encChars, List.map_cons, toNat_ofNat_lt (show 16 * v + l < 256 by omega)]

theorem foldr_gebHexStep (cs : List Char) :
    HexRel (hexR cs) (Const.foldr gebHexStep (leaf 1, [], GebBoot.«Prelude.none») (encChars cs)) :=
  List.rec (motive := fun cs ↦ HexRel (hexR cs)
      (Const.foldr gebHexStep (leaf 1, [], GebBoot.«Prelude.none») (encChars cs)))
    ⟨rfl, rfl⟩ (fun c _ ih ↦ gebHexStep_rel c ih) cs

theorem foldl_hexStep_none (cs : List Char) : cs.foldl hexStep none = none :=
  List.rec (motive := fun cs ↦ cs.foldl hexStep none = none) rfl (fun _ _ ih ↦ ih) cs

theorem hexR_cons (c : Char) (cs : List Char) : hexR (c :: cs) = hexRStep c (hexR cs) := rfl

/-- The left fold of {name}`Geb.Kernel.Document.hexStep` from the bytes {lit}`acc`, the latest
first, decodes what the right fold {lit}`hexR` decodes. -/
theorem foldl_hexStep (cs : List Char) : ∀ acc : List Char,
    (∀ bs, hexR cs = some (bs, none) →
      cs.foldl hexStep (some (acc, none)) = some (bs.reverse ++ acc, none)) ∧
    (∀ bs l h, hexR cs = some (bs, some l) →
      cs.foldl hexStep (some (acc, some h)) =
        some (bs.reverse ++ Char.ofNat (16 * h + l) :: acc, none)) ∧
    (hexR cs = none → ∀ p, cs.foldl hexStep (some (acc, p)) = none) := by
  refine List.rec (motive := fun cs ↦ ∀ acc : List Char,
    (∀ bs, hexR cs = some (bs, none) →
      cs.foldl hexStep (some (acc, none)) = some (bs.reverse ++ acc, none)) ∧
    (∀ bs l h, hexR cs = some (bs, some l) →
      cs.foldl hexStep (some (acc, some h)) =
        some (bs.reverse ++ Char.ofNat (16 * h + l) :: acc, none)) ∧
    (hexR cs = none → ∀ p, cs.foldl hexStep (some (acc, p)) = none)) ?_ ?_ cs
  · intro acc
    refine ⟨fun bs h ↦ ?_, fun bs l h' h ↦ ?_, fun h ↦ ?_⟩
    · cases h
      rfl
    · cases h
    · cases h
  · intro a rest ih acc
    rw [hexR_cons]
    unfold hexRStep
    cases hr : hexR rest with
    | none =>
      refine ⟨fun bs h ↦ (nomatch h), fun bs l h' h ↦ (nomatch h), fun _ p ↦ ?_⟩
      rw [List.foldl_cons]
      cases hs : hexStep (some (acc, p)) a with
      | none => exact foldl_hexStep_none rest
      | some st => exact (ih st.1).2.2 hr st.2
    | some r =>
      obtain ⟨bs, q⟩ := r
      cases hv : hexVal a with
      | none =>
        have hs : ∀ p, hexStep (some (acc, p)) a = none := fun p ↦ by
          simp only [hexStep, Option.bind_some, hv, Option.map_none]
        refine ⟨fun bs h ↦ (nomatch h), fun bs l h' h ↦ (nomatch h), fun _ p ↦ ?_⟩
        rw [List.foldl_cons, hs]
        exact foldl_hexStep_none rest
      | some v =>
        cases q with
        | none =>
          refine ⟨fun bs' h ↦ (nomatch h), fun bs' l h' h ↦ ?_, fun h ↦ (nomatch h)⟩
          cases h
          rw [List.foldl_cons]
          have hs : hexStep (some (acc, some h')) a =
              some (Char.ofNat (16 * h' + v) :: acc, none) := by
            simp only [hexStep, Option.bind_some, hv, Option.map_some]
          rw [hs]
          exact (ih _).1 _ hr
        | some l =>
          refine ⟨fun bs' h ↦ ?_, fun bs' l' h' h ↦ (nomatch h), fun h ↦ (nomatch h)⟩
          cases h
          rw [List.foldl_cons]
          have hs : hexStep (some (acc, none)) a = some (acc, some v) := by
            simp only [hexStep, Option.bind_some, hv, Option.map_some]
          rw [hs, (ih acc).2.1 bs l v hr]
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

theorem succ_mod_two (n : ℕ) : ((n + 1) % 2 == 0) = !(n % 2 == 0) := by
  rw [beq_nat, beq_nat]
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h
  · rw [decide_eq_true h, decide_eq_false (show (n + 1) % 2 ≠ 0 by omega)]
    rfl
  · rw [decide_eq_false (show n % 2 ≠ 0 by omega), decide_eq_true (show (n + 1) % 2 = 0 by omega)]
    rfl

/-- The right fold {lit}`hexR` ends with a low digit pending exactly after an odd number of
digits. -/
theorem hexR_parity (cs : List Char) :
    ∀ bs q, hexR cs = some (bs, q) → q.isNone = (cs.length % 2 == 0) := by
  refine List.rec (motive := fun cs ↦
    ∀ bs q, hexR cs = some (bs, q) → q.isNone = (cs.length % 2 == 0)) ?_ ?_ cs
  · intro bs q h
    cases h
    rfl
  · intro a rest ih bs q h
    rw [hexR_cons] at h
    unfold hexRStep at h
    rw [List.length_cons, succ_mod_two]
    cases hr : hexR rest with
    | none => rw [hr] at h; cases h
    | some r =>
      obtain ⟨bs', q'⟩ := r
      rw [hr] at h
      cases hv : hexVal a with
      | none => simp only [Option.bind_some, hv, Option.map_none] at h; cases h
      | some v =>
        rw [← ih bs' q' hr]
        cases q' with
        | none =>
          simp only [Option.bind_some, hv, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at h
          rw [← h.2]
          rfl
        | some l =>
          simp only [Option.bind_some, hv, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at h
          rw [← h.2]
          rfl

/-- The left fold of {name}`Geb.Kernel.Document.hexStep` ends with a high digit pending exactly
when it began with one after an even number of digits, or without one after an odd number. -/
theorem foldl_hexStep_parity (cs : List Char) : ∀ acc p bs q,
    cs.foldl hexStep (some (acc, p)) = some (bs, q) →
      q.isNone = (p.isNone == (cs.length % 2 == 0)) := by
  refine List.rec (motive := fun cs ↦ ∀ acc p bs q,
    cs.foldl hexStep (some (acc, p)) = some (bs, q) →
      q.isNone = (p.isNone == (cs.length % 2 == 0))) ?_ ?_ cs
  · intro acc p bs q h
    cases h
    cases p <;> rfl
  · intro a rest ih acc p bs q h
    rw [List.foldl_cons] at h
    rw [List.length_cons, succ_mod_two]
    cases hs : hexStep (some (acc, p)) a with
    | none => rw [hs, foldl_hexStep_none] at h; cases h
    | some st =>
      rw [hs] at h
      rw [ih st.1 st.2 bs q h]
      cases hv : hexVal a with
      | none => simp only [hexStep, Option.bind_some, hv, Option.map_none] at hs; cases hs
      | some v =>
        cases p with
        | none =>
          simp only [hexStep, Option.bind_some, hv, Option.map_some, Option.some.injEq] at hs
          rw [← hs]
          cases (rest.length % 2 == 0) <;> rfl
        | some h' =>
          simp only [hexStep, Option.bind_some, hv, Option.map_some, Option.some.injEq] at hs
          rw [← hs]
          cases (rest.length % 2 == 0) <;> rfl

theorem decodeHex_eq (cs : List Char) :
    GebBoot.«Reader.decodeHex» (encChars cs) =
      encOpt ((decodeHex cs).map fun bs ↦ Const.node (leaf 0) (encChars bs)) := by
  rw [decodeHex_geb, SerializeMirror.length_eq]
  change (if (ofBool ((encChars cs).length % 2 == 0)).label ≠ 0 then _ else _) = _
  rw [ite_ofBool]
  have hrel := foldr_gebHexStep cs
  generalize Const.foldr gebHexStep (leaf 1, [], GebBoot.«Prelude.none») (encChars cs) = r at hrel ⊢
  have hlen : (encChars cs).length = cs.length := List.length_map ..
  rw [hlen]
  unfold decodeHex
  cases hr : hexR cs with
  | none =>
    rw [hr] at hrel
    change r.1 = leaf 0 at hrel
    rw [(foldl_hexStep cs []).2.2 hr none, hrel]
    cases (cs.length % 2 == 0) <;> rfl
  | some p =>
    obtain ⟨bs, q⟩ := p
    rw [hr] at hrel
    obtain ⟨rfl, -⟩ := hrel
    have hp := hexR_parity cs bs q hr
    cases q with
    | none =>
      rw [(foldl_hexStep cs []).1 bs hr, ← hp]
      simp only [List.append_nil, List.reverse_reverse]
      rfl
    | some l =>
      rw [← hp]
      cases hf : cs.foldl hexStep (some ([], none)) with
      | none => rfl
      | some st =>
        obtain ⟨bs', q'⟩ := st
        have := foldl_hexStep_parity cs [] none bs' q' hf
        rw [← hp] at this
        cases q' with
        | none => cases this
        | some _ => rfl

/-! ## Base-64 atoms -/

theorem base64Val_lt {c : Char} {v : ℕ} (h : base64Val c = some v) : v < 64 := by
  unfold base64Val isDigit at h
  split at h
  · rename_i h1
    cases h
    have := of_decide_eq_true (Bool.and_eq_true_iff.mp h1).2
    omega
  · split at h
    · rename_i h2
      cases h
      have := of_decide_eq_true (Bool.and_eq_true_iff.mp h2).2
      omega
    · split at h
      · rename_i h3
        cases h
        have := of_decide_eq_true (Bool.and_eq_true_iff.mp h3).2
        omega
      · split at h
        · cases h
          omega
        · split at h
          · cases h
            omega
          · cases h

theorem div_lt_of_lt_mul {w k m : ℕ} (hw : w < k * m) : w / k < m :=
  Nat.lt_of_not_le fun h ↦
    Nat.not_lt.mpr (Nat.le_trans (Nat.mul_le_mul_left k h) (Nat.mul_div_le w k)) hw

theorem iter_two (r : ℕ) :
    Const.iter (fun x ↦ Const.mul x (leaf 2)) (leaf 1) (leaf r) = leaf (2 ^ r) :=
  Nat.rec (motive := fun r ↦
      Const.iter (fun x ↦ Const.mul x (leaf 2)) (leaf 1) (leaf r) = leaf (2 ^ r))
    rfl (fun r ih ↦ by
      change Const.mul (Const.iter (fun x ↦ Const.mul x (leaf 2)) (leaf 1) (leaf r)) (leaf 2) = _
      rw [ih]
      rfl) r

/-- The state of the decoder of base-64 atoms written in Geb that a state of
{name}`Geb.Kernel.Document.base64Step` denotes: a failure has the leaf 0 first, and the bits not
yet a byte are fewer than their number allows. -/
def B64Rel : Option (List Char × ℕ × ℕ × ℕ) → Tree × List Tree × Tree × Tree × Tree → Prop
  | none, r => r.1 = leaf 0
  | some (bs, acc, bits, pad), r =>
    r = (leaf 1, encChars bs, leaf acc, leaf bits, leaf pad) ∧ acc < 2 ^ bits

theorem base64Step_rel (c : Char) {o : Option (List Char × ℕ × ℕ × ℕ)}
    {r : Tree × List Tree × Tree × Tree × Tree} (h : B64Rel o r) :
    B64Rel (base64Step o c) (GebBoot.«Reader.base64Step» r (leaf c.toNat)) := by
  cases o with
  | none =>
    change r.1 = leaf 0 at h
    change (GebBoot.«Reader.base64Step» r (leaf c.toNat)).1 = leaf 0
    unfold GebBoot.«Reader.base64Step»
    rw [h]
    exact h
  | some st =>
    obtain ⟨bs, acc, bits, pad⟩ := st
    obtain ⟨rfl, hacc⟩ := h
    unfold GebBoot.«Reader.base64Step» base64Step
    dsimp only
    rw [ite_eq_leaf, ite_lt_leaf, ite_eq_leaf, base64Val_eq]
    simp only [Option.bind_some, beq_char, bne, show '='.toNat = 61 from rfl]
    cases h61 : (c.toNat == 61)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hp : (pad == 0)
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hv : base64Val c with
        | none => rfl
        | some v =>
          have hv' := base64Val_lt hv
          have e1 : 2 ^ (bits + 6) = 2 ^ bits * 64 := by rw [Nat.pow_add]
          have hs : GebBoot.«Prelude.isSome» (encNat (some v)) = ofBool true := rfl
          have hlt : Const.lt (Const.add (leaf bits) (leaf 6)) (leaf 8) =
            ofBool (decide (bits + 6 < 8)) := rfl
          have hi : Const.iter (fun x ↦ Const.mul x (leaf 2)) (leaf 1)
            (Const.sub (Const.add (leaf bits) (leaf 6)) (leaf 8)) =
              leaf (2 ^ (bits + 6 - 8)) := iter_two _
          rw [hs, ite_ofBool, hlt, ite_ofBool, hi]
          simp only [Option.map_some, ↓reduceIte]
          by_cases hb : bits + 6 < 8
          · simp only [hb, decide_true, ↓reduceIte, show ¬bits + 6 ≥ 8 by omega]
            exact ⟨rfl, by omega⟩
          · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte,
              show bits + 6 ≥ 8 by omega]
            have e3 : 2 ^ (bits + 6 - 8) * 256 = 2 ^ (bits + 6) := by
              rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
            have hw : 64 * acc + v < 2 ^ (bits + 6 - 8) * 256 := by omega
            refine ⟨?_, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
            simp only [encChars, List.map_cons,
              toNat_ofNat_lt (n := (64 * acc + v) / 2 ^ (bits + 6 - 8)) (div_lt_of_lt_mul hw)]
            rfl
    · simp only [↓reduceIte]
      by_cases hp2 : pad < 2
      · simp only [hp2, decide_true, ↓reduceIte]
        exact ⟨rfl, hacc⟩
      · simp only [hp2, decide_false, Bool.false_eq_true, ↓reduceIte]
        rfl

theorem foldl_base64Step (cs : List Char) : ∀ (o : Option (List Char × ℕ × ℕ × ℕ))
    (r : Tree × List Tree × Tree × Tree × Tree), B64Rel o r →
      B64Rel (cs.foldl base64Step o)
        ((encChars cs).foldl (fun x2 x1 ↦ GebBoot.«Reader.base64Step» x2 x1) r) :=
  List.rec (motive := fun cs ↦ ∀ (o : Option (List Char × ℕ × ℕ × ℕ))
      (r : Tree × List Tree × Tree × Tree × Tree), B64Rel o r →
        B64Rel (cs.foldl base64Step o)
          ((encChars cs).foldl (fun x2 x1 ↦ GebBoot.«Reader.base64Step» x2 x1) r))
    (fun _ _ h ↦ h) (fun c _ ih _ _ h ↦ ih _ _ (base64Step_rel c h)) cs

theorem decodeBase64_eq (cs : List Char) :
    GebBoot.«Reader.decodeBase64» (encChars cs) =
      encOpt ((decodeBase64 cs).map fun bs ↦ Const.node (leaf 0) (encChars bs)) := by
  unfold GebBoot.«Reader.decodeBase64»
  rw [SerializeMirror.reverseIter_eq]
  dsimp only [Const.foldr]
  rw [List.foldr_reverse]
  have h := foldl_base64Step cs (some ([], 0, 0, 0)) (leaf 1, [], leaf 0, leaf 0, leaf 0)
    ⟨rfl, Nat.zero_lt_one⟩
  generalize (encChars cs).foldl (fun x2 x1 ↦ GebBoot.«Reader.base64Step» x2 x1)
    (leaf 1, [], leaf 0, leaf 0, leaf 0) = r at h ⊢
  unfold decodeBase64
  cases hf : cs.foldl base64Step (some ([], 0, 0, 0)) with
  | none =>
    rw [hf] at h
    change r.1 = leaf 0 at h
    rw [h]
    rfl
  | some st =>
    obtain ⟨bs, acc, bits, pad⟩ := st
    rw [hf] at h
    obtain ⟨rfl, -⟩ := h
    change (if (ofBool (decide (bits < 6))).label ≠ 0 then _ else _) = _
    rw [ite_ofBool, SerializeMirror.reverseIter_eq, encChars_reverse]
    by_cases hb : bits < 6
    · simp only [hb, decide_true, ↓reduceIte]
      rfl
    · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
      rfl

/-! ## Decimal lengths -/

/-- The value of a decimal digit. -/
def digVal (c : Char) : ℕ := c.toNat - 48

theorem digitsLEAux_zero_right (f : ℕ) : Csexp.digitsLEAux f 0 = [] := by
  cases f <;> rfl

theorem ofLE_ne_zero (L : List ℕ) : L ≠ [] → L.getLast? ≠ some 0 → Csexp.ofLE L ≠ 0 := by
  refine List.rec (motive := fun L ↦ L ≠ [] → L.getLast? ≠ some 0 → Csexp.ofLE L ≠ 0)
    (fun h ↦ absurd rfl h) (fun d L' ih _ hl ↦ ?_) L
  rw [Csexp.ofLE_cons]
  cases L' with
  | nil =>
    have : d ≠ 0 := fun h ↦ hl (by rw [h]; rfl)
    omega
  | cons e L'' =>
    have h1 : (e :: L'').getLast? ≠ some 0 := by
      rw [List.getLast?_cons] at hl ⊢
      rw [List.getLast?_cons] at hl
      exact hl
    have := ih (List.cons_ne_nil e L'') h1
    omega

theorem digitsLEAux_ofLE (L : List ℕ) : (∀ d ∈ L, d < 10) → L.getLast? ≠ some 0 →
    ∀ f, Csexp.ofLE L ≤ f → Csexp.digitsLEAux f (Csexp.ofLE L) = L := by
  refine List.rec (motive := fun L ↦ (∀ d ∈ L, d < 10) → L.getLast? ≠ some 0 →
    ∀ f, Csexp.ofLE L ≤ f → Csexp.digitsLEAux f (Csexp.ofLE L) = L)
    (fun _ _ f _ ↦ digitsLEAux_zero_right f) (fun d L' ih h10 hl f hf ↦ ?_) L
  have hn := ofLE_ne_zero (d :: L') (List.cons_ne_nil d L') hl
  have hd : d < 10 := h10 d List.mem_cons_self
  have h10' : ∀ e ∈ L', e < 10 := fun e he ↦ h10 e (List.mem_cons_of_mem d he)
  have hl' : L'.getLast? ≠ some 0 := by
    cases L' with
    | nil => exact fun h ↦ by cases h
    | cons e L'' =>
      rw [List.getLast?_cons] at hl ⊢
      rw [List.getLast?_cons] at hl
      exact hl
  rw [Csexp.ofLE_cons] at hf hn ⊢
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  rw [Csexp.digitsLEAux_succ, ite_eq_right hn,
    show (d + 10 * Csexp.ofLE L') % 10 = d by omega,
    show (d + 10 * Csexp.ofLE L') / 10 = Csexp.ofLE L' by omega,
    ih h10' hl' f' (by omega)]

theorem digitsLEAux_nil {f m : ℕ} (hm : m ≤ f) (h : Csexp.digitsLEAux f m = []) : m = 0 := by
  cases f with
  | zero => omega
  | succ f =>
    rw [Csexp.digitsLEAux_succ] at h
    by_cases h0 : m = 0
    · exact h0
    · rw [ite_eq_right h0] at h
      cases h

theorem digitsLEAux_last (f : ℕ) : ∀ n, n ≤ f → (Csexp.digitsLEAux f n).getLast? ≠ some 0 := by
  refine Nat.rec (motive := fun f ↦ ∀ n, n ≤ f → (Csexp.digitsLEAux f n).getLast? ≠ some 0)
    (fun n _ h ↦ by cases h) (fun f ih n hn ↦ ?_) f
  rw [Csexp.digitsLEAux_succ]
  by_cases h0 : n = 0
  · rw [ite_eq_left h0]
    exact fun h ↦ by cases h
  · rw [ite_eq_right h0, List.getLast?_cons]
    cases ht : (Csexp.digitsLEAux f (n / 10)).getLast? with
    | none =>
      have h1 : Csexp.digitsLEAux f (n / 10) = [] := List.getLast?_eq_none_iff.mp ht
      have h2 := digitsLEAux_nil (by omega) h1
      intro h
      have h3 : n % 10 = 0 := Option.some.inj h
      omega
    | some x =>
      have := ih (n / 10) (by omega)
      rw [ht] at this
      exact this

theorem digit_ge {c : Char} (h : isDigit c = true) : 48 ≤ c.toNat ∧ c.toNat ≤ 57 :=
  ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1, of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩

theorem digVal_digitChar {d : ℕ} (h : d < 10) : digVal (Csexp.digitChar d) = d := by
  unfold digVal Csexp.digitChar
  rw [toNat_ofNat_lt (by omega)]
  omega

theorem digitChar_digVal {c : Char} (h : isDigit c = true) : Csexp.digitChar (digVal c) = c := by
  unfold digVal Csexp.digitChar
  rw [show 48 + (c.toNat - 48) = c.toNat by have := digit_ge h; omega]
  exact Char.ofNat_toNat c

theorem mapM_charDigit (B : List Char) (hd : ∀ c ∈ B, isDigit c = true) :
    B.mapM Csexp.charDigit = some (B.map digVal) := by
  refine List.rec (motive := fun B ↦ (∀ c ∈ B, isDigit c = true) →
    B.mapM Csexp.charDigit = some (B.map digVal)) (fun _ ↦ rfl) (fun c B ih hd ↦ ?_) B hd
  have hc : Csexp.charDigit c = some (digVal c) := by
    unfold Csexp.charDigit
    rw [show (decide (48 ≤ c.toNat) && decide (c.toNat ≤ 57)) = true from hd c List.mem_cons_self]
    rfl
  rw [List.mapM_cons, hc, ih fun c' h ↦ hd c' (List.mem_cons_of_mem c h)]
  rfl

theorem getLast?_map' {α β : Type} (f : α → β) (l : List α) :
    (l.map f).getLast? = l.getLast?.map f := by
  cases l with
  | nil => rfl
  | cons a l =>
    exact List.rec (motive := fun l ↦ ∀ a, ((a :: l).map f).getLast? = (a :: l).getLast?.map f)
      (fun _ ↦ rfl) (fun b _ ih _ ↦ ih b) l a

theorem decOf_eq_iff (cur : List Char) (hne : cur ≠ []) (hd : ∀ c ∈ cur, isDigit c = true) :
    Csexp.decOf (Csexp.ofLE (cur.map digVal)) = cur.reverse ↔
      ¬(1 < cur.length ∧ digVal (cur.getLast hne) = 0) := by
  have hL : (cur.map digVal).getLast? = some (digVal (cur.getLast hne)) := by
    rw [getLast?_map', List.getLast?_eq_some_getLast hne]
    rfl
  have h10 : ∀ d ∈ cur.map digVal, d < 10 := fun d hm ↦ by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    have := digit_ge (hd c hc)
    unfold digVal
    omega
  have hchars : (cur.map digVal).reverse.map Csexp.digitChar = cur.reverse := by
    rw [List.map_reverse, List.map_map]
    congr 1
    exact (List.map_congr_left fun c hc ↦ digitChar_digVal (hd c hc)).trans (List.map_id' cur)
  constructor
  · intro h ⟨hlen, h0⟩
    unfold Csexp.decOf at h
    by_cases hv : Csexp.ofLE (cur.map digVal) = 0
    · rw [ite_eq_left hv] at h
      have := congrArg List.length h
      rw [List.length_reverse] at this
      simp only [List.length_cons, List.length_nil] at this
      omega
    · rw [ite_eq_right hv] at h
      have h' := congrArg List.reverse h
      rw [List.map_reverse, List.reverse_reverse, List.reverse_reverse] at h'
      have hdl : Csexp.digitsLE (Csexp.ofLE (cur.map digVal)) ≠ [] := fun he ↦
        hne (by rw [← h', he]; rfl)
      have hg := congrArg List.getLast? h'
      rw [getLast?_map', List.getLast?_eq_some_getLast hdl,
        List.getLast?_eq_some_getLast hne] at hg
      have htop := Option.some.inj hg
      have hlt := Csexp.digitsLE_lt _ _ (List.getLast_mem hdl)
      have hnz : (Csexp.digitsLE (Csexp.ofLE (cur.map digVal))).getLast? ≠ some 0 :=
        digitsLEAux_last _ _ (Nat.le_refl (Csexp.ofLE (cur.map digVal)))
      rw [List.getLast?_eq_some_getLast hdl] at hnz
      rw [← htop, digVal_digitChar hlt] at h0
      exact hnz (by rw [h0])
  · intro h
    by_cases h0 : digVal (cur.getLast hne) = 0
    · have hlen : cur.length = 1 := by
        have : cur.length ≠ 0 := fun h' ↦ hne (List.length_eq_zero_iff.mp h')
        have h1 : ¬1 < cur.length := fun h1 ↦ h ⟨h1, h0⟩
        omega
      obtain ⟨c, rfl⟩ : ∃ c, cur = [c] := List.length_eq_one_iff.mp hlen
      have hc : c = '0' := by
        have := digit_ge (hd c List.mem_cons_self)
        change c.toNat - 48 = 0 at h0
        exact Char.toNat_inj.mp (by change c.toNat = 48; omega)
      subst hc
      rfl
    · have hl : (cur.map digVal).getLast? ≠ some 0 := by
        rw [hL]
        exact fun h' ↦ h0 (Option.some.inj h')
      have hne' : cur.map digVal ≠ [] := fun h' ↦ hne (List.map_eq_nil_iff.mp h')
      have hv := ofLE_ne_zero _ hne' hl
      unfold Csexp.decOf Csexp.digitsLE
      rw [ite_eq_right hv, digitsLEAux_ofLE _ h10 hl _ (Nat.le_refl _), hchars]

/-- The value of a decimal length written in the shortest form, as
{name}`Geb.Kernel.Document.decimal?` reads it: a numeral of more than one digit beginning with the
digit zero is not in the shortest form. -/
theorem decimal_eq (cur : List Char) (hne : cur ≠ []) (hd : ∀ c ∈ cur, isDigit c = true) :
    decimal? cur.reverse =
      if 1 < cur.length ∧ digVal (cur.getLast hne) = 0 then none
      else some (Csexp.ofLE (cur.map digVal)) := by
  have hd' : ∀ c ∈ cur.reverse, isDigit c = true := fun c h ↦ hd c (List.mem_reverse.mp h)
  unfold decimal? Csexp.digitsVal
  rw [mapM_charDigit _ hd', Option.map_some, Option.bind_some, List.map_reverse,
    List.reverse_reverse]
  by_cases hc : 1 < cur.length ∧ digVal (cur.getLast hne) = 0
  · rw [ite_eq_left hc]
    have : Csexp.decOf (Csexp.ofLE (cur.map digVal)) ≠ cur.reverse :=
      fun h ↦ (decOf_eq_iff cur hne hd).mp h hc
    rw [ite_eq_right (by rw [beq_iff_eq]; exact this)]
  · rw [ite_eq_right hc, ite_eq_left (by rw [beq_iff_eq]; exact (decOf_eq_iff cur hne hd).mpr hc)]

theorem foldr_digits (cur : List Char) :
    Const.foldr (fun x4 x5 ↦ Const.add (Const.sub x4 (leaf 48)) (Const.mul (leaf 10) x5))
      (leaf 0) (encChars cur) = leaf (Csexp.ofLE (cur.map digVal)) :=
  List.rec (motive := fun cur ↦
      Const.foldr (fun x4 x5 ↦ Const.add (Const.sub x4 (leaf 48)) (Const.mul (leaf 10) x5))
        (leaf 0) (encChars cur) = leaf (Csexp.ofLE (cur.map digVal)))
    rfl (fun c cur ih ↦ by
      change Const.add (Const.sub (leaf c.toNat) (leaf 48)) (Const.mul (leaf 10)
        (Const.foldr _ (leaf 0) (encChars cur))) = _
      rw [ih]
      rfl) cur

/-- A conjunction written in Geb as a conditional. -/
theorem ite_and_leaf (a b : Bool) : (if a = true then ofBool b else leaf 0) = ofBool (a && b) := by
  cases a <;> rfl

theorem lengthStep_eq (s : LexState) (hne : s.cur ≠ [])
    (hd : ∀ c ∈ s.cur, isDigit c = true) (c : Char) :
    GebBoot.«Reader.lengthStep» (encToksRev s.toks) (encChars s.cur) (leaf c.toNat) =
      img (lengthStep s c) := by
  have hrev : s.cur.reverse = s.cur.getLast hne :: s.cur.dropLast.reverse := by
    conv => lhs; rw [← List.dropLast_append_getLast hne]
    rw [List.reverse_append]
    rfl
  have hlast := digit_ge (hd _ (List.getLast_mem hne))
  unfold GebBoot.«Reader.lengthStep» lengthStep
  dsimp only
  rw [decimal_eq s.cur hne hd, SerializeMirror.reverseIter_eq, encChars_reverse,
    SerializeMirror.length_eq, ite_lt_leaf, hrev]
  change (if (if decide (1 < (encChars (s.cur.getLast hne :: s.cur.dropLast.reverse)).length) =
    true then ofBool ((s.cur.getLast hne).toNat == 48) else leaf 0).label ≠ 0 then _ else _) = _
  rw [ite_and_leaf, ite_ofBool, foldr_digits]
  have hlen : (encChars (s.cur.getLast hne :: s.cur.dropLast.reverse)).length = s.cur.length := by
    rw [← hrev, encChars, List.length_map, List.length_reverse]
  rw [hlen]
  by_cases hc : 1 < s.cur.length ∧ digVal (s.cur.getLast hne) = 0
  · rw [ite_eq_left hc, decide_eq_true hc.1, beq_nat,
      decide_eq_true (show (s.cur.getLast hne).toNat = 48 by unfold digVal at hc; omega)]
    rfl
  · rw [ite_eq_right hc]
    have hb : (decide (1 < s.cur.length) && ((s.cur.getLast hne).toNat == 48)) = false := by
      rw [beq_nat]
      cases h1 : decide (1 < s.cur.length)
      · rfl
      · rw [decide_eq_false fun h0 ↦ hc ⟨of_decide_eq_true h1, by unfold digVal; omega⟩]
        rfl
    rw [hb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    repeat rw [ite_eq_leaf]
    simp only [beq_char, apply_ite img]
    rfl

/-! ## The lexer's step

The step of the lexer written in Geb at a state whose mode has the label {lit}`k`, one
statement for each label, each by the definition. -/

section Dispatch

open GebBoot

variable (T C : List Tree) (x : Tree)

theorem gStep_idle : «Reader.lexStep» (T, C, leaf 0) x = «Reader.idleStep» T x := rfl

theorem gStep_bare : «Reader.lexStep» (T, C, leaf 1) x =
    if («Reader.isTokenChar» x).label ≠ 0 then «Reader.lexIn» T (x :: C) (leaf 1)
    else «Reader.idleStep» («Reader.atomTok» C :: T) x := rfl

theorem gStep_numeral : «Reader.lexStep» (T, C, leaf 2) x =
    if («Reader.isDigit» x).label ≠ 0 then «Reader.lexIn» T (x :: C) (leaf 2)
    else if (if («Reader.isTokenChar» x).label ≠ 0 then leaf 1
      else if (Const.eq x (leaf 34)).label ≠ 0 then leaf 1
      else if (Const.eq x (leaf 35)).label ≠ 0 then leaf 1
      else Const.eq x (leaf 124)).label ≠ 0 then «Reader.lengthStep» T C x
    else «Reader.idleStep» («Reader.atomTok» C :: T) x := rfl

theorem gStep_hole : «Reader.lexStep» (T, C, leaf 3) x =
    if (if («Reader.isTokenChar» x).label ≠ 0 then
        (if («Reader.nonEmpty» C).label ≠ 0 then leaf 1
        else if («Reader.isDigit» x).label ≠ 0 then leaf 0 else leaf 1)
      else leaf 0).label ≠ 0 then «Reader.lexIn» T (x :: C) (leaf 3)
    else if («Reader.nonEmpty» C).label ≠ 0 then «Reader.idleStep» («Reader.holeToks» C T) x
    else «Reader.lexFail» := rfl

theorem gStep_comment : «Reader.lexStep» (T, C, leaf 4) x =
    if (Const.eq x (leaf 10)).label ≠ 0 then «Reader.lexIdle» T else (T, C, leaf 4) := rfl

theorem gStep_verbatim (n : ℕ) : «Reader.lexStep» (T, C, Const.node (leaf 12) [leaf n]) x =
    if (Const.lt (leaf n) (leaf 2)).label ≠ 0 then «Reader.lexIdle» («Reader.atomTok» (x :: C) :: T)
    else «Reader.lexIn» T (x :: C) (Const.node (leaf 12) [Const.sub (leaf n) (leaf 1)]) := rfl

theorem gStep_str (w : Tree) : «Reader.lexStep» (T, C, Const.node (leaf 5) [w]) x =
    «Reader.strStep» T C w x := rfl

theorem gStep_esc (w : Tree) : «Reader.lexStep» (T, C, Const.node (leaf 6) [w]) x =
    if («Prelude.isSome» («Reader.escChar» x)).label ≠ 0 then
      «Reader.lexIn» T («Prelude.get» («Reader.escChar» x) :: C) («Reader.withLen» (leaf 5) w)
    else if (Const.eq x (leaf 120)).label ≠ 0 then
      «Reader.lexIn» T C (Const.node (leaf 9) [w, leaf 0, leaf 0])
    else if («Reader.inRange» x (leaf 48) (leaf 55)).label ≠ 0 then
      «Reader.lexIn» T C (Const.node (leaf 10) [w, leaf 1, Const.sub x (leaf 48)])
    else if (Const.eq x (leaf 13)).label ≠ 0 then «Reader.lexIn» T C («Reader.withLen» (leaf 7) w)
    else if (Const.eq x (leaf 10)).label ≠ 0 then «Reader.lexIn» T C («Reader.withLen» (leaf 8) w)
    else «Reader.lexFail» := rfl

theorem gStep_escCR (w : Tree) : «Reader.lexStep» (T, C, Const.node (leaf 7) [w]) x =
    if (Const.eq x (leaf 10)).label ≠ 0 then «Reader.lexIn» T C («Reader.withLen» (leaf 5) w)
    else «Reader.strStep» T C w x := rfl

theorem gStep_escLF (w : Tree) : «Reader.lexStep» (T, C, Const.node (leaf 8) [w]) x =
    if (Const.eq x (leaf 13)).label ≠ 0 then «Reader.lexIn» T C («Reader.withLen» (leaf 5) w)
    else «Reader.strStep» T C w x := rfl

theorem gStep_hex (w : Tree) (n v : ℕ) :
    «Reader.lexStep» (T, C, Const.node (leaf 9) [w, leaf n, leaf v]) x =
    if («Prelude.isSome» («Reader.hexVal» x)).label ≠ 0 then
      (if (Const.eq (leaf n) (leaf 1)).label ≠ 0 then
        «Reader.lexIn» T
          (Const.add (Const.mul (leaf 16) (leaf v)) («Prelude.get» («Reader.hexVal» x)) :: C)
          («Reader.withLen» (leaf 5) w)
      else «Reader.lexIn» T C (Const.node (leaf 9) [w, leaf 1, «Prelude.get» («Reader.hexVal» x)]))
    else «Reader.lexFail» := rfl

theorem gStep_oct (w : Tree) (n v : ℕ) :
    «Reader.lexStep» (T, C, Const.node (leaf 10) [w, leaf n, leaf v]) x =
    if («Reader.inRange» x (leaf 48) (leaf 55)).label ≠ 0 then
      (if (Const.eq (leaf n) (leaf 2)).label ≠ 0 then
        (if (Const.lt (Const.add (Const.mul (leaf 8) (leaf v)) (Const.sub x (leaf 48)))
            (leaf 256)).label ≠ 0 then
          «Reader.lexIn» T (Const.add (Const.mul (leaf 8) (leaf v)) (Const.sub x (leaf 48)) :: C)
            («Reader.withLen» (leaf 5) w)
        else «Reader.lexFail»)
      else «Reader.lexIn» T C (Const.node (leaf 10)
        [w, Const.add (leaf n) (leaf 1),
          Const.add (Const.mul (leaf 8) (leaf v)) (Const.sub x (leaf 48))]))
    else «Reader.lexFail» := rfl

theorem gStep_hexAtom (w : Tree) : «Reader.lexStep» (T, C, Const.node (leaf 13) [w]) x =
    if («Reader.isSpace» x).label ≠ 0 then (T, C, Const.node (leaf 13) [w])
    else if («Prelude.isSome» («Reader.hexVal» x)).label ≠ 0 then
      «Reader.lexIn» T (x :: C) (Const.node (leaf 13) [w])
    else if (Const.eq x (leaf 35)).label ≠ 0 then
      (if («Prelude.isSome» («Reader.decodeHex» («Prelude.reverseIter» C))).label ≠ 0 then
        «Reader.endAtom» T w
          (Const.children («Prelude.get» («Reader.decodeHex» («Prelude.reverseIter» C))))
      else «Reader.lexFail»)
    else «Reader.lexFail» := rfl

theorem gStep_base64 (w : Tree) : «Reader.lexStep» (T, C, Const.node (leaf 14) [w]) x =
    if («Reader.isSpace» x).label ≠ 0 then (T, C, Const.node (leaf 14) [w])
    else if (if («Prelude.isSome» («Reader.base64Val» x)).label ≠ 0 then leaf 1
      else Const.eq x (leaf 61)).label ≠ 0 then «Reader.lexIn» T (x :: C) (Const.node (leaf 14) [w])
    else if (Const.eq x (leaf 124)).label ≠ 0 then
      (if («Prelude.isSome» («Reader.decodeBase64» («Prelude.reverseIter» C))).label ≠ 0 then
        «Reader.endAtom» T w
          (Const.children («Prelude.get» («Reader.decodeBase64» («Prelude.reverseIter» C))))
      else «Reader.lexFail»)
    else «Reader.lexFail» := rfl

theorem gStep_fail : «Reader.lexStep» «Reader.lexFail» x = «Reader.lexFail» := rfl

end Dispatch

theorem atomTok_eq (cur : List Char) :
    GebBoot.«Reader.atomTok» (encChars cur) = Const.node (leaf 3) (encChars cur.reverse) := by
  unfold GebBoot.«Reader.atomTok»
  rw [SerializeMirror.reverseIter_eq, encChars_reverse]

theorem holeToks_eq (toks : List Tok) (g : Bool) (cur : List Char) :
    GebBoot.«Reader.holeToks» (encChars cur) (encToksRev toks) =
      encToksRev (.hole g cur.reverse :: toks) := by
  unfold GebBoot.«Reader.holeToks»
  rw [atomTok_eq]
  rfl

theorem nonEmpty_eq (cur : List Char) :
    GebBoot.«Reader.nonEmpty» (encChars cur) = ofBool (!cur.isEmpty) := by
  cases cur <;> rfl

theorem img_ok (toks : List Tok) (cur : List Char) (m : Mode) (br : ℕ) (g : Bool) :
    img ⟨toks, cur, m, br, g, true⟩ = (encToksRev toks, encCur m cur, encMode m) := rfl

theorem cons_atom (toks : List Tok) (g : Bool) (bs : List Char) :
    Const.node (leaf 3) (encChars bs) :: encToksRev toks = encToksRev (.atom g bs :: toks) := rfl

theorem isSome_encOpt (o : Option Tree) :
    GebBoot.«Prelude.isSome» (encOpt o) = ofBool o.isSome := by
  cases o <;> rfl

theorem isSome_encNat (o : Option ℕ) :
    GebBoot.«Prelude.isSome» (encNat o) = ofBool o.isSome := by
  cases o <;> rfl

theorem cond_hole (a e d : Bool) :
    (if a = true then (if (!e) = true then leaf 1 else if d = true then leaf 0 else leaf 1)
      else leaf 0) = ofBool (a && !(e && d)) := by
  cases a <;> cases e <;> cases d <;> rfl

/-- The facts about a state of {name}`Geb.Kernel.Document.lexStep` on which the agreement of a
step rests: a numeral's characters are digits, one at least, and the high digit of a
hexadecimal escape is a digit's value. -/
def LexInv (s : LexState) : Prop :=
  (s.mode = .numeral → s.cur ≠ [] ∧ ∀ c ∈ s.cur, isDigit c = true) ∧
    ∀ n v w, s.mode = .hex n v w → v < 16

theorem lexStep_eq (s : LexState) (hi : LexInv s) (c : Char) :
    GebBoot.«Reader.lexStep» (img s) (leaf c.toNat) = img (lexStep s c) := by
  obtain ⟨toks, cur, mode, br, g, ok⟩ := s
  cases ok
  · rfl
  cases mode with
  | idle => exact idleStep_eq toks br c
  | bare =>
    rw [img_ok]
    dsimp only [encCur, encMode]
    rw [gStep_bare]
    rw [isTokenChar_eq, ite_ofBool, atomTok_eq, cons_atom toks g, idleStep_eq _ 0]
    simp only [lexStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, apply_ite img]
    rfl
  | numeral =>
    obtain ⟨hne, hd⟩ := hi.1 rfl
    have hl := lengthStep_eq ⟨toks, cur, .numeral, br, g, true⟩ hne hd c
    dsimp only at hl
    rw [img_ok]
    dsimp only [encCur, encMode]
    rw [gStep_numeral]
    rw [isDigit_eq, ite_ofBool, isTokenChar_eq, ite_ofBool]
    repeat rw [ite_eq_leaf]
    rw [eq_ofBool]
    repeat rw [ite_or]
    rw [ite_ofBool, hl, atomTok_eq, cons_atom toks g, idleStep_eq _ 0]
    simp only [lexStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, apply_ite img, beq_char,
      Bool.or_assoc]
    rfl
  | hole =>
    rw [img_ok]
    dsimp only [encCur, encMode]
    rw [gStep_hole]
    rw [isTokenChar_eq, nonEmpty_eq, isDigit_eq]
    repeat rw [ite_ofBool]
    rw [cond_hole, ite_ofBool, holeToks_eq toks g, idleStep_eq _ 0]
    simp only [lexStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, apply_ite img]
    cases cur.isEmpty <;> rfl
  | comment =>
    rw [img_ok]
    dsimp only [encCur, encMode]
    rw [gStep_comment, ite_eq_leaf]
    simp only [lexStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, apply_ite img, beq_char]
    rfl
  | str w =>
    rw [img_ok]
    dsimp only [encCur, encMode]
    rw [gStep_str]
    exact strStep_eq ⟨toks, cur, .str w, br, g, true⟩ rfl w c
  | esc w =>
    rw [img_ok]
    dsimp only [encCur, encMode]
    rw [gStep_esc]
    rw [escChar_eq, inRange_eq, ite_ofBool]
    repeat rw [ite_eq_leaf]
    cases h : escChar c with
    | some d =>
      simp only [lexStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h]
      rfl
    | none =>
      simp only [lexStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h, apply_ite img,
        beq_char]
      rfl
  | escCR w =>
    rw [img_ok]
    dsimp only [encCur, encMode]
    rw [gStep_escCR, ite_eq_leaf, strStep_eq ⟨toks, cur, .str w, br, g, true⟩ rfl]
    simp only [lexStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, apply_ite img, beq_char]
    rfl
  | escLF w =>
    rw [img_ok]
    dsimp only [encCur, encMode]
    rw [gStep_escLF, ite_eq_leaf, strStep_eq ⟨toks, cur, .str w, br, g, true⟩ rfl]
    simp only [lexStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, apply_ite img, beq_char]
    rfl
  | hex n v w =>
    have hv := hi.2 n v w rfl
    rw [img_ok]
    dsimp only [encCur, encMode]
    rw [gStep_hex]
    rw [hexVal_eq]
    cases h : hexVal c with
    | none =>
      simp only [lexStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h]
      rfl
    | some d =>
      have hd := hexVal_lt h
      rw [ite_eq_leaf]
      by_cases hn : n = 1
      · subst hn
        simp only [lexStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h,
          show ((1 : ℕ) == 1) = true from rfl]
        change _ = (encToksRev toks, leaf (Char.ofNat (16 * v + d)).toNat :: encChars cur,
          encMode (.str w))
        rw [toNat_ofNat_lt (show 16 * v + d < 256 by omega)]
        rfl
      · simp only [lexStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h, beq_nat,
          decide_eq_false hn]
        rfl
  | oct n v w =>
    rw [img_ok]
    dsimp only [encCur, encMode]
    rw [gStep_oct, inRange_eq, ite_ofBool, ite_eq_leaf,
      show Const.add (Const.mul (leaf 8) (leaf v)) (Const.sub (leaf c.toNat) (leaf 48)) =
        leaf (8 * v + (c.toNat - 48)) from rfl, ite_lt_leaf]
    simp only [lexStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hr : (decide (48 ≤ c.toNat) && decide (c.toNat ≤ 55)) = true
    · simp only [hr, ↓reduceIte]
      by_cases hn : n = 2
      · subst hn
        simp only [show ((2 : ℕ) == 2) = true from rfl, ↓reduceIte]
        by_cases hw : 8 * v + (c.toNat - 48) < 256
        · simp only [hw, decide_true, ↓reduceIte]
          change _ = (encToksRev toks, leaf (Char.ofNat (8 * v + (c.toNat - 48))).toNat ::
            encChars cur, encMode (.str w))
          rw [toNat_ofNat_lt hw]
          rfl
        · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte]
          rfl
      · simp only [beq_nat, decide_eq_false hn, Bool.false_eq_true, ↓reduceIte]
        rfl
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]
      rfl
  | verbatim n =>
    rw [img_ok]
    dsimp only [encCur, encMode]
    rw [gStep_verbatim, ite_lt_leaf,
      show leaf c.toNat :: encChars cur = encChars (c :: cur) from rfl, atomTok_eq,
      cons_atom toks g]
    simp only [lexStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hn : n ≤ 1
    · rw [decide_eq_true (show n < 2 by omega)]
      simp only [hn, ↓reduceIte]
      rfl
    · rw [decide_eq_false (show ¬n < 2 by omega)]
      simp only [hn, Bool.false_eq_true, ↓reduceIte]
      rfl
  | hexAtom w =>
    rw [img_ok]
    dsimp only [encCur, encMode]
    rw [gStep_hexAtom, isSpace_eq, ite_ofBool, hexVal_eq, isSome_encNat, ite_ofBool,
      ite_eq_leaf, SerializeMirror.reverseIter_eq, encChars_reverse, decodeHex_eq, isSome_encOpt,
      ite_ofBool]
    cases hd : decodeHex cur.reverse with
    | none =>
      simp only [lexStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd, Option.map_none,
        Option.isSome_none, apply_ite img, beq_char]
      rfl
    | some bs =>
      rw [show Const.children (GebBoot.«Prelude.get» (encOpt (Option.map
        (fun bs ↦ Const.node (leaf 0) (encChars bs)) (some bs)))) = encChars bs from
        RoseTree.children_node 0 _,
        endAtom_eq toks g]
      simp only [lexStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd, Option.map_some,
        Option.isSome_some, apply_ite img, beq_char]
      rfl
  | base64 w =>
    rw [img_ok]
    dsimp only [encCur, encMode]
    rw [gStep_base64, isSpace_eq, ite_ofBool, ite_eq_leaf, base64Val_eq, isSome_encNat,
      ite_ofBool, eq_ofBool, ite_or, ite_ofBool, SerializeMirror.reverseIter_eq, encChars_reverse,
      decodeBase64_eq, isSome_encOpt, ite_ofBool]
    cases hd : decodeBase64 cur.reverse with
    | none =>
      simp only [lexStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd, Option.map_none,
        Option.isSome_none, apply_ite img, beq_char]
      rfl
    | some bs =>
      rw [show Const.children (GebBoot.«Prelude.get» (encOpt (Option.map
        (fun bs ↦ Const.node (leaf 0) (encChars bs)) (some bs)))) = encChars bs from
        RoseTree.children_node 0 _,
        endAtom_eq toks g]
      simp only [lexStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd, Option.map_some,
        Option.isSome_some, apply_ite img, beq_char]
      rfl

/-- A state whose mode is not a numeral, nor a hexadecimal escape whose high digit is not yet
read, satisfies {name}`LexInv`. -/
local macro "inv_triv" : tactic =>
  `(tactic| (refine ⟨fun h ↦ ?_, fun _ _ _ h ↦ ?_⟩ <;> cases h <;> omega))

theorem lexInv_idleStep (toks : List Tok) (n : ℕ) (ch : Char) : LexInv (idleStep toks n ch) := by
  unfold idleStep
  dsimp only
  repeat' split
  any_goals inv_triv
  exact ⟨fun _ ↦ ⟨List.cons_ne_nil _ _, fun d hd ↦ by
    rcases List.mem_cons.mp hd with rfl | h
    · assumption
    · cases h⟩, fun _ _ _ h ↦ (by cases h)⟩

theorem lexInv_endAtom (toks : List Tok) (g : Bool) (want : Option ℕ) (bs : List Char) :
    LexInv (endAtom toks g want bs) := by
  unfold endAtom
  split_ifs <;> inv_triv

theorem lexInv_strStep (s : LexState) (want : Option ℕ) (ch : Char) :
    LexInv (strStep s want ch) := by
  unfold strStep
  split_ifs
  · exact lexInv_endAtom ..
  all_goals inv_triv

theorem lexInv_lengthStep (s : LexState) (ch : Char) : LexInv (lengthStep s ch) := by
  unfold lengthStep
  repeat' split
  all_goals inv_triv

/-- {name}`Geb.Kernel.Document.lexStep` preserves {name}`LexInv`. -/
theorem lexInv_lexStep (s : LexState) (hi : LexInv s) (c : Char) : LexInv (lexStep s c) := by
  obtain ⟨toks, cur, mode, br, g, ok⟩ := s
  cases ok
  · exact hi
  cases mode with
  | numeral =>
    obtain ⟨hne, hd⟩ := hi.1 rfl
    simp only [lexStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h1 h2
    · exact ⟨fun _ ↦ ⟨List.cons_ne_nil _ _, fun d hd' ↦ by
        rcases List.mem_cons.mp hd' with rfl | h
        · exact h1
        · exact hd _ h⟩, fun _ _ _ h ↦ (by cases h)⟩
    · exact lexInv_lengthStep ..
    · exact lexInv_idleStep ..
  | hex n v w =>
    simp only [lexStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · next d hd =>
      split_ifs
      · inv_triv
      · exact ⟨fun h ↦ (by cases h), fun _ _ _ h ↦ by cases h; exact hexVal_lt hd⟩
    · inv_triv
  | _ =>
    simp only [lexStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    repeat' split
    all_goals first
      | exact lexInv_idleStep ..
      | exact lexInv_strStep ..
      | exact lexInv_endAtom ..
      | inv_triv

/-! ## The lexer -/

/-- The tree of a list of tokens, as the lexer written in Geb returns it. -/
def encToks (ts : List Tok) : Tree := Const.node (leaf 0) (ts.flatMap encTok)

theorem encToksRev_reverse (ts : List Tok) :
    (encToksRev ts).reverse = ts.reverse.flatMap encTok :=
  List.rec (motive := fun ts ↦ (encToksRev ts).reverse = ts.reverse.flatMap encTok) rfl
    (fun t ts ih ↦ by
      simp only [encToksRev, List.flatMap_cons, List.reverse_append, List.reverse_reverse,
        List.reverse_cons, List.flatMap_append] at ih ⊢
      rw [ih, List.flatMap_nil, List.append_nil]) ts

theorem lexEnd_eq (s : LexState) :
    GebBoot.«Reader.lexEnd» (img s) = encOpt ((lexEnd s).map encToks) := by
  obtain ⟨toks, cur, mode, br, g, ok⟩ := s
  cases ok
  · rfl
  cases mode with
  | idle =>
    change GebBoot.«Prelude.some» (Const.node (leaf 0)
      (GebBoot.«Prelude.reverseIter» (encToksRev toks))) = _
    rw [SerializeMirror.reverseIter_eq, encToksRev_reverse]
    rfl
  | comment =>
    change GebBoot.«Prelude.some» (Const.node (leaf 0)
      (GebBoot.«Prelude.reverseIter» (encToksRev toks))) = _
    rw [SerializeMirror.reverseIter_eq, encToksRev_reverse]
    simp only [lexEnd, encToks, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      List.reverse_cons, List.flatMap_append, List.flatMap_singleton, encTok, List.append_nil]
    rfl
  | bare | numeral =>
    change GebBoot.«Prelude.some» (Const.node (leaf 0)
      (GebBoot.«Prelude.reverseIter» (GebBoot.«Reader.atomTok» (encChars cur) :: encToksRev toks)))
      = _
    rw [atomTok_eq, cons_atom toks g, SerializeMirror.reverseIter_eq, encToksRev_reverse]
    rfl
  | hole =>
    change (if (GebBoot.«Reader.nonEmpty» (encChars cur)).label ≠ 0 then
      GebBoot.«Prelude.some» (Const.node (leaf 0) (GebBoot.«Prelude.reverseIter»
        (GebBoot.«Reader.holeToks» (encChars cur) (encToksRev toks))))
      else GebBoot.«Prelude.none») = _
    rw [nonEmpty_eq, ite_ofBool, holeToks_eq toks g, SerializeMirror.reverseIter_eq,
      encToksRev_reverse]
    simp only [lexEnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases cur.isEmpty <;> rfl
  | _ => rfl

theorem foldl_lexStep (cs : List Char) : ∀ s : LexState, LexInv s →
    (encChars cs).foldl GebBoot.«Reader.lexStep» (img s) = img (cs.foldl lexStep s) :=
  List.rec (motive := fun cs ↦ ∀ s : LexState, LexInv s →
      (encChars cs).foldl GebBoot.«Reader.lexStep» (img s) = img (cs.foldl lexStep s))
    (fun _ _ ↦ rfl)
    (fun c cs ih s hi ↦ by
      change (encChars cs).foldl GebBoot.«Reader.lexStep»
        (GebBoot.«Reader.lexStep» (img s) (leaf c.toNat)) = _
      rw [lexStep_eq s hi, ih _ (lexInv_lexStep s hi c)]
      rfl) cs

theorem foldr_bytes (cs : List Char) :
    Const.foldr (fun x1 x2 ↦ if (Const.lt x1 (leaf 256)).label ≠ 0 then x2 else leaf 0) (leaf 1)
      (encChars cs) = ofBool (cs.all isByte) :=
  List.rec (motive := fun cs ↦ Const.foldr
      (fun x1 x2 ↦ if (Const.lt x1 (leaf 256)).label ≠ 0 then x2 else leaf 0) (leaf 1)
      (encChars cs) = ofBool (cs.all isByte)) rfl
    (fun c cs ih ↦ by
      change (if (Const.lt (leaf c.toNat) (leaf 256)).label ≠ 0 then Const.foldr _ (leaf 1)
        (encChars cs) else leaf 0) = _
      rw [ih, ite_lt_leaf, ite_and_leaf]
      rfl) cs

/-- The lexer written in Geb agrees with {name}`Geb.Kernel.Document.lex` on every text. -/
theorem tokenize_eq (text : List Char) :
    GebBoot.«Reader.tokenize» (encChars text) = encOpt ((lex text).map encToks) := by
  unfold GebBoot.«Reader.tokenize»
  rw [foldr_bytes, ite_ofBool, SerializeMirror.reverseIter_eq]
  unfold lex
  cases text.all isByte
  · rfl
  · change GebBoot.«Reader.lexEnd» (List.foldr _ (img LexState.init) (encChars text).reverse) = _
    rw [List.foldr_reverse, foldl_lexStep text _ ⟨fun h ↦ (by cases h), fun _ _ _ h ↦ (by cases h)⟩,
      lexEnd_eq]
    rfl

/-! ## The parser -/

/-- The trees of a frame's elements, the latest first, as the parser written in Geb holds them:
the trees of the S-expressions without their trivia. -/
def frameImg (f : Frame) : List Tree := f.items.map fun e ↦ sexpTree e.erase

/-- The state of the parser written in Geb that a state of
{name}`Geb.Kernel.Document.readStep` denotes: a stack of frames, the innermost first, as the
stack of their elements' trees, and an empty stack, which no token extends, as the failure. -/
def parseImg : Option (List Frame) → Tree × List (List Tree)
  | some (f :: fs) => (leaf 1, frameImg f :: fs.map frameImg)
  | _ => GebBoot.«Reader.fail»

theorem sexpTree_erase_atom (tr : Trivia) (s : List Char) :
    sexpTree (RoseTree.erase (RoseTree.node (tr, some s) [] : SExpr)) =
      Const.node (leaf 1) (Const.children (Const.node (leaf 3) (encChars s))) := by
  rw [RoseTree.erase, RoseTree.map_node, sexpTree_node]
  exact (congrArg (Const.node (leaf 1)) (RoseTree.children_node _ _)).symm

theorem sexpTree_erase_list (tr : Trivia) (cs : List SExpr) :
    sexpTree (RoseTree.erase (RoseTree.node (tr, none) cs : SExpr)) =
      Const.node (leaf 2) (cs.map fun e ↦ sexpTree e.erase) := by
  rw [RoseTree.erase, RoseTree.map_node, sexpTree_node, List.map_map]
  rfl

theorem foldl_parse_fail (xs : List Tree) :
    xs.foldl GebBoot.«Reader.parseStep» GebBoot.«Reader.fail» = GebBoot.«Reader.fail» :=
  List.rec (motive := fun xs ↦
      xs.foldl GebBoot.«Reader.parseStep» GebBoot.«Reader.fail» = GebBoot.«Reader.fail»)
    rfl (fun _ _ ih ↦ ih) xs

/-- The tokens the lexer written in Geb writes for a token carry the image of a state of
{name}`Geb.Kernel.Document.readStep` to the image of the state after the token. -/
theorem parseTok_eq (o : Option (List Frame)) (t : Tok) :
    (encTok t).foldl GebBoot.«Reader.parseStep» (parseImg o) = parseImg (readStep o t) := by
  rcases o with _ | _ | ⟨f, fs⟩
  · exact foldl_parse_fail _
  · cases t <;> exact foldl_parse_fail _
  cases t with
  | lp g => rfl
  | comment g s => rfl
  | atom g s =>
    change (leaf 1, (Const.node (leaf 1) (Const.children (Const.node (leaf 3) (encChars s))) ::
      frameImg f) :: fs.map frameImg) = _
    rw [← sexpTree_erase_atom ⟨f.pend.reverse, g, []⟩]
    rfl
  | hole g s =>
    change (leaf 1, (Const.node (leaf 2) (GebBoot.«Prelude.reverseIter»
      [Const.node (leaf 1) (Const.children (Const.node (leaf 3) (encChars s))),
        Const.node (leaf 1) (Const.children (Const.node (leaf 3) (encChars kwHole)))]) ::
      frameImg f) :: fs.map frameImg) = _
    rw [← sexpTree_erase_atom Trivia.none, ← sexpTree_erase_atom Trivia.none,
      SerializeMirror.reverseIter_eq]
    change _ = (leaf 1, (sexpTree (RoseTree.erase (holeForm ⟨f.pend.reverse, g, []⟩ s)) ::
      frameImg f) :: fs.map frameImg)
    rw [holeForm, sexpTree_erase_list]
    rfl
  | rp =>
    cases fs with
    | nil => rfl
    | cons e fs =>
      change (leaf 1, (Const.node (leaf 2) (GebBoot.«Prelude.reverseIter» (frameImg f)) ::
        frameImg e) :: fs.map frameImg) = (leaf 1, (sexpTree (RoseTree.erase
          (RoseTree.node (⟨f.lead, f.gap, f.pend.reverse⟩, none) f.items.reverse : SExpr)) ::
        frameImg e) :: fs.map frameImg)
      rw [sexpTree_erase_list, SerializeMirror.reverseIter_eq, frameImg, List.map_reverse]

theorem foldl_parse (ts : List Tok) : ∀ o : Option (List Frame),
    (ts.flatMap encTok).foldl GebBoot.«Reader.parseStep» (parseImg o) =
      parseImg (ts.foldl readStep o) :=
  List.rec (motive := fun ts ↦ ∀ o : Option (List Frame),
      (ts.flatMap encTok).foldl GebBoot.«Reader.parseStep» (parseImg o) =
        parseImg (ts.foldl readStep o))
    (fun _ ↦ rfl)
    (fun t ts ih o ↦ by
      rw [List.flatMap_cons, List.foldl_append, parseTok_eq, ih]
      rfl) ts

/-- The reader written in Geb agrees with {name}`Geb.Kernel.readSExps` on every text. -/
theorem readSExps_eq (text : List Char) :
    GebBoot.«Reader.readSExps» (encChars text) =
      encOpt ((readSExps text).map fun es ↦ Const.node (leaf 0) (es.map sexpTree)) := by
  unfold GebBoot.«Reader.readSExps»
  dsimp only
  rw [tokenize_eq]
  unfold readSExps readDoc
  cases lex text with
  | none => rfl
  | some ts =>
    change (if (ofBool true).label ≠ 0 then _ else _) = _
    rw [ite_ofBool]
    simp only [ite_true, Option.bind_some]
    have hc : Const.children (encToks ts) = ts.flatMap encTok := RoseTree.children_node _ _
    have hf : Const.foldr (fun x2 x3 ↦ GebBoot.«Reader.parseStep» x3 x2) (leaf 1, [[]])
        (GebBoot.«Prelude.reverseIter»
          (Const.children (GebBoot.«Prelude.get» (encOpt (Option.map encToks (some ts)))))) =
        parseImg (ts.foldl readStep (some [Frame.start [] false])) := by
      change Const.foldr _ (parseImg (some [Frame.start [] false]))
        (GebBoot.«Prelude.reverseIter» (Const.children (encToks ts))) = _
      rw [hc, SerializeMirror.reverseIter_eq, Const.foldr, List.foldr_reverse, foldl_parse]
    rw [hf]
    generalize ts.foldl readStep (some [Frame.start [] false]) = r
    rcases r with _ | _ | ⟨f, _ | ⟨e, fs⟩⟩
    · rfl
    · rfl
    · change GebBoot.«Prelude.some» (Const.node (leaf 0)
        (GebBoot.«Prelude.reverseIter» (frameImg f))) = _
      rw [SerializeMirror.reverseIter_eq, frameImg, ← List.map_reverse]
      simp only [Option.map_some, List.map_map]
      rfl
    · rfl

/-! ## The reader's output -/

/-- Every element of every frame of a stack of {name}`Geb.Kernel.Document.readStep`, its trivia
erased, is in the domain {name}`GebTests.Prototypes.Kernel.ModulesMirror.Plain`. -/
def FramesPlain : Option (List Frame) → Prop
  | some fs => ∀ f ∈ fs, ∀ e ∈ f.items, Plain e.erase
  | none => True

theorem erase_node (l : Trivia × Option (List Char)) (cs : List SExpr) :
    RoseTree.erase (RoseTree.node l cs : SExpr) = RoseTree.node l.2 (cs.map RoseTree.erase) :=
  RoseTree.map_node _ _ _

theorem framesPlain_step (o : Option (List Frame)) (h : FramesPlain o) (t : Tok) :
    FramesPlain (readStep o t) := by
  rcases o with _ | _ | ⟨f, fs⟩
  · trivial
  · cases t <;> trivial
  simp only [FramesPlain, List.forall_mem_cons] at h
  cases t with
  | lp g =>
    simp only [readStep, FramesPlain, List.forall_mem_cons, Frame.start, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, true_and]
    exact h
  | comment g s => exact (List.forall_mem_cons.mpr h)
  | atom g s =>
    refine List.forall_mem_cons.mpr ⟨List.forall_mem_cons.mpr ⟨?_, h.1⟩, h.2⟩
    rw [erase_node]
    exact plain_atom s
  | hole g s =>
    refine List.forall_mem_cons.mpr ⟨List.forall_mem_cons.mpr ⟨?_, h.1⟩, h.2⟩
    rw [holeForm, erase_node, bareAtom, bareAtom]
    simp only [List.map_cons, List.map_nil, erase_node]
    exact plain_slist (by simp only [List.forall_mem_cons]; exact
      ⟨plain_atom _, plain_atom _, fun _ h ↦ nomatch h⟩)
  | rp =>
    cases fs with
    | nil => trivial
    | cons e fs =>
      simp only [List.forall_mem_cons] at h
      refine List.forall_mem_cons.mpr ⟨List.forall_mem_cons.mpr ⟨?_, h.2.1⟩, h.2.2⟩
      rw [erase_node]
      exact plain_slist fun c hc ↦ by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
        exact h.1 d (List.mem_reverse.mp hd)

theorem framesPlain_foldl (ts : List Tok) : ∀ o, FramesPlain o →
    FramesPlain (ts.foldl readStep o) :=
  List.rec (motive := fun ts ↦ ∀ o, FramesPlain o → FramesPlain (ts.foldl readStep o))
    (fun _ h ↦ h) (fun t _ ih o h ↦ ih _ (framesPlain_step o h t)) ts

/-- Every S-expression {name}`Geb.Kernel.readSExps` reads is in the domain {name}`Plain`. -/
theorem readSExps_plain {text : List Char} {es : List SExp} (h : readSExps text = some es) :
    ∀ e ∈ es, Plain e := by
  unfold readSExps readDoc at h
  cases hl : lex text with
  | none => simp only [hl, Option.bind_none, Option.map_none, reduceCtorEq] at h
  | some ts =>
    have hp := framesPlain_foldl ts (some [Frame.start [] false])
      (fun f hf e he ↦ by
        rw [List.mem_singleton.mp hf] at he
        exact nomatch he)
    simp only [hl, Option.bind_some] at h
    revert hp h
    generalize ts.foldl readStep (some [Frame.start [] false]) = r
    rcases r with _ | _ | ⟨f, _ | ⟨g, fs⟩⟩ <;> intro hp h <;> cases h
    intro e he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    exact hp f List.mem_cons_self d (List.mem_reverse.mp hd)

/-! ## The reader followed by the module elaboration -/

/-- The reader written in Geb followed by its module elaboration, as a program reading a file
runs them, agrees with {name}`Geb.Kernel.readSExps` followed by
{name}`Geb.Kernel.expandModules` on every text. -/
theorem readExpand_eq (text : List Char) :
    (let sx := GebBoot.«Reader.readSExps» (encChars text)
     if (GebBoot.«Prelude.isSome» sx).label ≠ 0 then
       GebBoot.«Modules.expandModules» (Const.children (GebBoot.«Prelude.get» sx))
     else GebBoot.«Prelude.none») =
      encOpt (((readSExps text).bind expandModules).map fun fs ↦
        Const.node (leaf 0) (fs.map sexpTree)) := by
  dsimp only
  rw [readSExps_eq]
  cases h : readSExps text with
  | none => rfl
  | some es =>
    change GebBoot.«Modules.expandModules» (Const.children (Const.node (leaf 0)
      (es.map sexpTree))) = _
    rw [show Const.children (Const.node (leaf 0) (es.map sexpTree)) = es.map sexpTree from
      RoseTree.children_node _ _, expandModules_eq es (readSExps_plain h)]
    rfl

end GebTests.Prototypes.Kernel.ReaderMirror
