/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import Geb.Prototypes.Kernel.Image
public import Geb.Prototypes.RoseTree.PackedWords

set_option doc.verso true

/-!
# The image reader retracts the writer

{name}`Geb.Kernel.readImage` recovers the tree of every image {name}`Geb.Kernel.writeImage`
writes, provided the tree's serialization has fewer than {lit}`2 ^ 64` bits, the bound of the
header's eight-byte bit count. The header is read back by
{name}`Geb.Kernel.imageBody_header`; the bit count is the number its bytes spell; the payload's
length and its padding bits pass the reader's checks because the serialization's buffer is well
formed ({name}`Geb.Packed.encode_spec`); and the payload decodes to the tree
({name}`Geb.Packed.decode_encode`).

## Main statements

* {lit}`readImage_writeImage` — the image reader retracts the image writer.

## Tags

bootstrap, kernel, image, serialization, retraction
-/

@[expose] public section

namespace Geb.Packed

/-- The digits {name}`Geb.Kernel.natBytes` writes, from a position, spell the number's digits
from that position. -/
theorem valOf_natBytes_aux (n : ℕ) : ∀ k m,
    valOf ((List.range' m k).map fun i ↦ (n / 256 ^ i % 256).toUInt8) =
      n / 256 ^ m % 256 ^ k := by
  intro k
  refine Nat.rec (fun m ↦ by simp [Nat.mod_one]) (fun k ih m ↦ ?_) k
  rw [List.range'_succ, List.map_cons, valOf_cons, ih (m + 1)]
  have hq : n / 256 ^ (m + 1) = n / 256 ^ m / 256 := by
    rw [Nat.div_div_eq_div_mul, pow_succ]
  rw [hq, pow_succ', mod_mul_of_pos _ _ _ (by decide) (Nat.pow_pos (by decide))]
  simp

end Geb.Packed

namespace Geb.Kernel

open Geb.Packed

/-- The bytes of a number below {lit}`2 ^ 64` spell the number. -/
theorem valOf_natBytes (n : ℕ) (h : n < 2 ^ 64) : valOf (natBytes n) = n := by
  rw [natBytes, List.range_eq_range', valOf_natBytes_aux]
  simp only [pow_zero, Nat.div_one]
  exact Nat.mod_eq_of_lt (by simpa using h)

theorem length_natBytes (n : ℕ) : (natBytes n).length = 8 := by simp [natBytes]

theorem bytesNat_eq_valOf (l : List UInt8) : bytesNat l = valOf l := rfl

/-- An image is the header, the bit count's bytes and the payload's bytes. -/
theorem writeImage_eq (t : Tree) : writeImage t =
    ⟨(imageHeader ++ (natBytes (encode t).nbits ++ (encode t).bytes.data.toList)).toArray⟩ := by
  apply ByteArray.ext
  simp [writeImage, ByteArray.data_append]

/-- The last byte of a well-formed payload has no bits set beyond the bit count, the check of
{name}`readImageBody`. -/
theorem last_lt (l : List UInt8) (n : ℕ) (hs : l.length = (n + 7) / 8) (hv : valOf l < 2 ^ n) :
    l.getLast?.all (fun b ↦ b.toNat / 2 ^ (8 - (8 * ((n + 7) / 8) - n)) == 0) = true := by
  rcases l.eq_nil_or_concat with rfl | ⟨L, x, rfl⟩
  · rfl
  rw [List.concat_eq_append] at hs hv ⊢
  rw [List.length_append, List.length_singleton] at hs
  rw [valOf_append, valOf_cons, valOf_nil, Nat.mul_zero, Nat.add_zero, pow256] at hv
  have hx : 2 ^ (8 * L.length) * x.toNat < 2 ^ (8 * L.length) * 2 ^ (n - 8 * L.length) := by
    rw [← pow_add, show 8 * L.length + (n - 8 * L.length) = n by omega]
    omega
  have hx' := lt_of_mul_lt_mul_left_nat hx
  simp only [List.getLast?_concat, Option.all_some, beq_iff_eq]
  rw [show 8 - (8 * ((n + 7) / 8) - n) = n - 8 * L.length by omega]
  exact Nat.div_eq_of_lt hx'

/-- The image reader retracts the image writer, for a tree whose serialization has fewer than
{lit}`2 ^ 64` bits. -/
theorem readImage_writeImage (t : Tree) (h : (encode t).nbits < 2 ^ 64) :
    readImage (writeImage t) = some t := by
  have hfit : LabelsFit t := labelsFit_of_length t (by rwa [← nbits_encode])
  have hg := (encode_spec t hfit).1
  rw [readImage, writeImage_eq, imageBody_header, Option.bind_some, readImageBody,
    readImageBodyWith]
  simp only [List.take_left' (length_natBytes _), List.drop_left' (length_natBytes _),
    bytesNat_eq_valOf, valOf_natBytes _ h]
  have hs : (encode t).bytes.data.toList.length = ((encode t).nbits + 7) / 8 := by
    simpa using hg.size
  split
  · rw [show (⟨⟨(encode t).bytes.data.toList.toArray⟩, (encode t).nbits⟩ : Buf) = encode t from rfl,
      decode_encode t hfit]
  · rename_i hc
    refine absurd ?_ hc
    simp only [List.length_append, length_natBytes, hs, beq_self_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by omega, trivial⟩, last_lt _ _ hs hg.lt⟩

end Geb.Kernel

end
