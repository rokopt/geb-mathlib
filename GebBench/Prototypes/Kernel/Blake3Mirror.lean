/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebTests.Prototypes.Kernel.Blake3Mirror

set_option doc.verso true in
/-!
# The hash written in Geb beside the host binding

For inputs of growing lengths, the time to hash the bytes {lit}`i % 251` at each position
{lit}`i`: by the host binding {name}`Geb.Blake3.hash`, on words of 32 bits; by the hash written in
Geb ({lit}`bootstrap/blake3.geb`), in the Lean the bootstrap compiler emits, bound to the host
binding ({name}`Geb.Blake3.Accelerate.hashRun`), which reads the leaves of the bytes and writes
those of the digest; and by the hash written in Geb with no function bound to it, which computes
the exclusive or, the rotations and the addition modulo {lit}`2^32` by arithmetic on natural
numbers. The three compute one function, which the run checks; the table measures what the
reading and the writing of the leaves cost the bound hash, and what the arithmetic costs the hash
written in Geb. The measurements of the latter stop after the first length at which it takes
longer than a bound.

## Main definitions

* {lit}`lengths` — the lengths measured.
* {lit}`run` — the measurements.

## Tags

hash, BLAKE3, acceleration, mirror, measurement, benchmark
-/

set_option doc.verso true

@[expose] public section

open GebMirror.Blake3

namespace GebBench.Prototypes.Kernel.Blake3Mirror

open Geb Geb.Kernel
open GebTests.Prototypes.Kernel.Blake3Mirror (input)
open scoped FinEnum

/-- The lengths measured: a block, a chunk, and from four chunks the powers of four up to a
mebibyte. -/
def lengths : List ℕ := [64, 1024, 4096, 16384, 65536, 262144, 1048576]

/-- The time to evaluate a value once, in microseconds, with the value. -/
def timeOnce {α : Type} (f : Unit → α) : IO (α × ℕ) := do
  let t₀ ← IO.monoNanosNow
  let a ← IO.lazyPure f
  let t₁ ← IO.monoNanosNow
  pure (a, (t₁ - t₀) / 1000)

set_option compiler.extract_closed false in
/-- Each row records the length and the times in microseconds of the host binding, of the hash
written in Geb bound to it, and of the hash written in Geb with no function bound to it, timed up
to the first length at which it takes longer than the bound. The run checks that the three
digests are one. Closed terms are evaluated when timed. -/
def run (bound : ℕ := 20000000) : IO Unit := do
  IO.println "bytes,lean_microseconds,bound_microseconds,geb_microseconds"
  (← IO.getStdout).flush
  let mut unbound := true
  for n in lengths do
    let bs := input n
    let ts := Blake3.Accelerate.encBytes bs
    let (d, tL) ← timeOnce fun _ ↦ Blake3.Accelerate.encBytes (Blake3.hash bs)
    let (dB, tB) ← timeOnce fun _ ↦ «Blake3.blake3$accel» ts
    if dB != d then throw (IO.userError s!"{n} bytes: the bound hash differs")
    let mut cell := ""
    if unbound then
      let (dG, tG) ← timeOnce fun _ ↦ «Blake3.blake3$geb» ts
      if dG != d then throw (IO.userError s!"{n} bytes: the hash written in Geb differs")
      cell := toString tG
      if tG > bound then unbound := false
    IO.println (",".intercalate [toString n, toString tL, toString tB, cell])
    (← IO.getStdout).flush

end GebBench.Prototypes.Kernel.Blake3Mirror

end
