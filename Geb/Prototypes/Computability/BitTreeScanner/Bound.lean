/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import Geb.Prototypes.Computability.BitTreeScanner.Steps
public import Geb.Prototypes.Computability.MultiTape.Rename
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option doc.verso true

/-!
# The two-pass tree scanner's time and space bound

{name}`Geb.BitTreeScanner.bitTreeScanner` decides {name}`Geb.BitTreeScanner.validBool`
in time affine in the input length and space logarithmic in it:
{name}`Geb.BitTreeScanner.halts_at` and
{name}`Geb.BitTreeScanner.outputString_eq` give the halting time as
{name}`Geb.BitTreeScanner.totalTime`, which {name}`Geb.BitTreeScanner.totalTime_le` bounds
by {lit}`14 * n + 4`, and {name}`Geb.BitTreeScanner.headsLE_runFrom` keeps
every head within {name}`Geb.BitTreeScanner.headBound`, three cells above the
input length's digit count, so each tape visits at most that many cells and
one.

The time bound is amortised: a chain of either counter runs outward through
the digits it absorbs at and back, but the chains sum to a constant per bit,
which the potentials of {name}`Geb.BitTreeScanner.cost_add_potential_le` and
{name}`Geb.BitTreeScanner.seekTime_add_le` account. The space bound is what the
counting pass buys: the leaf count and the ruler hold at most the input
length's digit count and two, the pending count at most that digit count
without leading zero, and no chain runs more than one cell past a count's
top.

## Main statements

* {lit}`Geb.BitTreeScanner.space_le` — the space used over the whole
  computation is at most {lit}`3 * (bound w + 4)`.
* {lit}`Geb.BitTreeScanner.computableInTimeAndSpace_validBool` — the machine
  computes {name}`Geb.BitTreeScanner.validBool`, singleton-listed, in the
  sense of {name}`Turing.MultiTapeTM.ComputesFunInTimeAndSpace`, in
  {lit}`14 * n + 4` steps and {lit}`3 * (n.bits.length + 4)` cells.

## Implementation notes

The bound is stated as the machine-specific predicate
{name}`Turing.MultiTapeTM.ComputesFunInTimeAndSpace`, the input and output
encoded along {name}`Geb.BitTreeScanner.boolEmb`, rather than as
{name}`Turing.MultiTapeTM.ComputableInTimeAndSpace`, whose machines read and
write {lit}`Bool`: the machine's alphabet is {lit}`Fin 4`, and the binary
re-encoding of its work alphabet that would witness the latter is the
remaining step.

The module is admitted to {lit}`GebMeta.classicalAllowedModules`. Its subject
is the correspondence between the machine and Cslib's
{name}`Turing.MultiTapeTM.ComputesFunInTimeAndSpace`, whose space conjunct rests
on {name}`Turing.MultiTapeNTM.RunPath.space`, a {name}`Finset.image` through
{name}`Turing.MultiTapeNTM.RunPath.visitedByTapeHead`; mathlib's {name}`Finset.image`
depends on {lit}`Classical.choice`, a root neither this repository nor Cslib
can remove without redefining the space measure.

## Tags

Turing machine, time complexity, space complexity, logarithmic space, tree,
Elias gamma code, amortised analysis
-/

@[expose] public section

namespace Geb.BitTreeScanner

open Turing MultiTapeTM Geb.BitTreeScanner
open MultiTapeNTM (RunPath)

variable (w : List Bool)

/-- A tape whose head stays within the bound over a run visits at most the
cells from {lit}`0` to the bound. -/
theorem spaceUsedByTape_le (cfg : Cfg 3 (Fin 4) (Fin stateCount) (w.map boolEmb)) (t : ℕ)
    (h : ∀ j ≤ t, HeadsLE w (bitTreeScanner.runFrom cfg j)) (i : Fin 3) :
    (RunPath.ofDeterministic bitTreeScanner cfg t).spaceUsedByTape i ≤ bound w + 4 := by
  rw [RunPath.spaceUsedByTape]
  refine le_trans (Finset.card_le_card (t := Finset.Icc 0 (headBound w)) ?_) ?_
  · intro z hz
    obtain ⟨_, ⟨t', rfl⟩, rfl⟩ := (RunPath.mem_visitedByTapeHead _).mp hz
    have ht' : (t' : ℕ) ≤ t := Nat.le_of_lt_succ t'.isLt
    rw [Finset.mem_Icc]
    exact h t' (by omega) i
  · rw [Int.card_Icc, headBound]
    omega

/-- The space used over a run whose heads stay within the bound is at most
{lit}`3 * (bound w + 4)`. -/
theorem space_le (cfg : Cfg 3 (Fin 4) (Fin stateCount) (w.map boolEmb)) (t : ℕ)
    (h : ∀ j ≤ t, HeadsLE w (bitTreeScanner.runFrom cfg j)) :
    (RunPath.ofDeterministic bitTreeScanner cfg t).space ≤ 3 * (bound w + 4) := by
  rw [space_eq_sum]
  refine le_trans (Finset.sum_le_sum fun i _ ↦ spaceUsedByTape_le w cfg t h i) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact le_of_eq rfl

/-- The two-pass tree scanner computes {name}`Geb.BitTreeScanner.validBool`,
singleton-listed, in {lit}`14 * n + 4` steps and {lit}`3 * (n.bits.length + 4)`
cells of space, the input and output encoded along
{name}`Geb.BitTreeScanner.boolEmb`. The statement is the machine-specific
{name}`Turing.MultiTapeTM.ComputesFunInTimeAndSpace` rather than
{name}`Turing.MultiTapeTM.ComputableInTimeAndSpace`, since the machine's alphabet
is {lit}`Fin 4` rather than {lit}`Bool`. -/
theorem computableInTimeAndSpace_validBool :
    bitTreeScanner.ComputesFunInTimeAndSpace (listEmb boolEmb) (listEmb boolEmb)
      (fun w : List Bool ↦ [validBool w]) (fun w ↦ 14 * w.length + 4)
      (fun w ↦ 3 * (w.length.bits.length + 4)) := fun w ↦
  computesInTimeAndSpace_of_halted (halts_at w)
    (by rw [initCfg_runFrom_output]; exact outputString_eq w) rfl (totalTime_le w)
    (space_le w _ _ (headsLE_runFrom w))

end Geb.BitTreeScanner
