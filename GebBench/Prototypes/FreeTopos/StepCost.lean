/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebBench.Prototypes.FreeTopos.Rules
public import GebTests.Prototypes.FreeTopos.Certificates

set_option doc.verso true

/-!
# The time of a step of conversion against its derivation's

The provers name a reduction by its step of conversion in place of the derivation it computes
where that derivation has more nodes than the provers' bound
({lit}`Geb.FreeTopos.Internal.stepBound`). Given a certificate written with the bound at zero,
every reduction that rewrites a step, and the committed certificate, written with the bound above
every derivation, the two hold the same tree but at the steps, where the committed one holds the
derivation the step replaces: a site. The certificate with steps is checked by the conversion
checker with each site's rewriting recorded, its context, hypotheses and term, as the check reaches
it; each recorded rewriting is then performed apart by the step, by the derivation, and by the step
with its rules reduced to those the derivation applies, and timed. A line is printed for each
recorded rewriting: the certificate, the site, the step's kind and fuel, its number of rules and of
the reduced ones, the derivation's nodes counted as a tree, the term's nodes, the three times in
nanoseconds, and whether the reduced step computes the derivation's result.

The bound's choice is the choice, at each site, between the step's time and the derivation's, and
between the step's size in the certificate and the derivation's; a bound on the derivation's nodes,
or on their ratio to the term's, is a predicate on the lines printed, so the check's time at any
such bound is the sum over the lines.

## Main definitions

* {lit}`Site` — a step with the derivation it replaces.
* {lit}`pair` — the certificate with steps, each site numbered, and the sites.
* {lit}`capturedCheck` — the conversion checker recording each site's rewritings.
* {lit}`measure` — the lines of one certificate.
* {lit}`run` — the lines of the certificates named in the environment.

## Tags

internal language, conversion, certificate, measurement, benchmark
-/

@[expose] public section

namespace GebBench.Prototypes.FreeTopos.StepCost

open Geb Geb.FreeTopos Geb.FreeTopos.Internal
open GebTests.Prototypes.FreeTopos
open PartialHorn (Tree)

/-- A step of the certificate with steps, and the derivation the committed certificate holds in its
place. -/
structure Site where
  /-- The step, a leaf. -/
  step : ConvDeriv
  /-- The derivation. -/
  deriv : ConvDeriv

/-- Whether a rule of the certificates is a step of the prover's reductions. -/
def isStep : ConvRule → Bool
  | .norm _ _ | .eval _ _ _ => true
  | _ => false

/-- The reading of two certificates together, numbering the sites. -/
abbrev Pairing := StateT (Array Site) (Except String)

/-- The step of {lit}`pair` at a node of the certificate with steps, given the committed
certificate's node at the same place. -/
def pairStep (l : ConvRule) (ks : List (ConvDeriv → Pairing (RoseTree (ConvRule × Option ℕ))))
    (a : ConvDeriv) : Pairing (RoseTree (ConvRule × Option ℕ)) :=
  if isStep l && !isStep a.label then do
    let s ← get
    set (s.push ⟨RoseTree.node l [], a⟩)
    pure (RoseTree.node (l, some s.size) [])
  else if ks.length = a.children.length then do
    let cs ← (ks.zip a.children).mapM fun (k, c) ↦ k c
    pure (RoseTree.node (l, none) cs)
  else throw s!"the certificates differ at a node of rule {Rules.convRuleName l}"

/-- The certificate with steps, each site numbered, given the committed certificate. -/
def pair (z a : ConvDeriv) : Pairing (RoseTree (ConvRule × Option ℕ)) :=
  RoseTree.elim pairStep z a

/-- A recorded rewriting: the site, the context, the hypotheses and the term. -/
abbrev Record := ℕ × List Tree × List Term × Term

/-- The implementation of {lit}`recorded`. -/
@[noinline] unsafe def recordedImpl {α : Type} (log : IO.Ref (Array Record)) (r : Record)
    (f : Unit → α) : α :=
  match unsafeIO (do log.modify (·.push r); IO.lazyPure f) with
  | .ok v => v
  | .error _ => f ()

/-- A result, after the rewriting that computes it is recorded. -/
@[implemented_by recordedImpl] def recorded {α : Type} (_log : IO.Ref (Array Record))
    (_r : Record) (f : Unit → α) : α :=
  f ()

/-- The conversion checker with its rewriting under weakened hypotheses
({name}`Geb.FreeTopos.Internal.convFastStep`), each site's rewriting recorded with the hypotheses
it reads. -/
def capturedCheck (log : IO.Ref (Array Record)) (G : Globals) (E : Array Entry) (R : List ℕ)
    (n : ℕ) : RoseTree (ConvRule × Option ℕ) → FastChecks :=
  RoseTree.para fun x cs ↦
    let c := convFastStep G E R n x.1 (cs.map fun (d, ch) ↦ (RoseTree.node d.label.1 [], ch))
    match x.2 with
    | some i => (fun Γ k Φ t ↦ recorded log (i, Γ, Φ.map (weakenBy k), t) fun _ ↦ c.1 Γ k Φ t, c.2)
    | none => c

/-- A tree's nodes, counted as a tree. -/
def nodes {α : Type} : RoseTree α → ℕ := RoseTree.elim fun _ ns ↦ 1 + ns.sum

/-- The rules a derivation applies at the roots of its rewritings: their names, the theorems'
indices and the hypotheses' indices. -/
def applied : ConvDeriv → List String × List ℕ × List ℕ :=
  RoseTree.elim fun l rs ↦
    let own : List String × List ℕ × List ℕ := match l with
      | .base (.thm j _ _ _) => ([], [j], [])
      | .base (.rwHyp i _) => ([], [], [i])
      | .base r => ([Rules.ruleName r], [], [])
      | _ => ([], [], [])
    rs.foldl (fun (a, b, c) (a', b', c') ↦ (a ++ a', b ++ b', c ++ c')) own

/-- The prover's rules a step names, reduced to those of the rules a derivation applies. -/
def reduce (rs : List NormRule) (used : List String × List ℕ × List ℕ) : List NormRule :=
  rs.filter fun
    | .rule r => used.1.contains (Rules.ruleName r)
    | .delta _ | .deltaBelow _ _ => used.1.contains "delta"
    | .unitVar => used.1.contains "unitEta"
    | .thm j _ | .thmAt j _ _ _ _ => used.2.1.contains j
    | .hyp i => used.2.2.contains i

/-- A step with its rules reduced, its kind, fuel and numbers of rules and of reduced rules. -/
def reduced (step : ConvDeriv) (used : List String × List ℕ × List ℕ) :
    ConvDeriv × String × ℕ × ℕ × ℕ :=
  match step.label with
  | .norm rs fuel => (RoseTree.node (.norm (reduce rs used) fuel) [], "norm", fuel, rs.length,
      (reduce rs used).length)
  | .eval rs fuel dp => (RoseTree.node (.eval (reduce rs used) fuel dp) [], "eval", fuel,
      rs.length, (reduce rs used).length)
  | _ => (step, "other", 0, 0, 0)

/-- A computation's result and its time in nanoseconds: the time of one run where it takes a
millisecond or more, and the least of three runs otherwise. -/
def timeNs {α : Type} (f : Unit → α) : IO (α × ℕ) := do
  let t₀ ← IO.monoNanosNow
  let r ← IO.lazyPure f
  let t₁ ← IO.monoNanosNow
  let mut best := t₁ - t₀
  if best < 1000000 then
    for _ in [0, 1] do
      let t₀ ← IO.monoNanosNow
      let _ ← IO.lazyPure f
      let t₁ ← IO.monoNanosNow
      best := min best (t₁ - t₀)
  pure (r, best)

/-- The constants of the program a search's developments are proved in. -/
def globalsOf (name : String) : Option Globals :=
  match name with
  | "weakening" => Weakening.program.map Weakening.Prog.G
  | "substitution" => Substitution.program.map Weakening.Prog.G
  | "tree-cases" => TreeCases.program.map Weakening.Prog.G
  | "expansion" => Expansion.program.map Weakening.Prog.G
  | "normalization" => Normalization.extended.map (·.1.G)
  | _ => Datatypes.extended3.map (·.1.G)

/-- The theorems of a committed certificate. -/
def thmsOfCert (name : String) : IO (List Thm) := do
  let text ← IO.FS.readFile s!"bootstrap/certificates/{name}.cert"
  let some ds := Stored.convDeclsOfText text
    | throw (IO.userError s!"the certificate {name} does not read")
  pure (ds.filterMap fun | .conv a _ => some a | _ => none)

set_option compiler.extract_closed false in
/-- The lines of one certificate a search writes: the committed one paired with the one with
steps in the directory {lit}`dir`, read after the theorems of the certificates the search continues
from and of those it writes before this one, {lit}`prior`. -/
def measure (dir : System.FilePath) (search name : String) (prior : List String) : IO Unit := do
  let some (reads, _) := Certificates.searches.lookup search
    | throw (IO.userError s!"no search {search}")
  let some G := globalsOf search
    | throw (IO.userError s!"{name}: the program does not translate")
  let mut before : List Thm := []
  for f in reads ++ prior do
    before := before ++ (← thmsOfCert f)
  let E₀ : Array Entry := (before.map Entry.language).toArray
  let some za := Stored.convDeclsOfText (← IO.FS.readFile (dir / s!"{name}.cert"))
    | throw (IO.userError s!"{name}: the certificate with steps does not read")
  let some aa := Stored.convDeclsOfText (← IO.FS.readFile s!"bootstrap/certificates/{name}.cert")
    | throw (IO.userError s!"{name}: the committed certificate does not read")
  unless za.length = aa.length do throw (IO.userError s!"{name}: the developments differ")
  let mut st : ConvState := (G, E₀, [])
  let mut site := 0
  for (z, a) in za.zip aa do
    match z, a with
    | .conv th cz, .conv _ ca =>
      let (t, sites) ← IO.ofExcept ((pair cz ca).run #[])
      let log ← IO.mkRef (#[] : Array Record)
      let (G, E, R) := st
      let ok ← IO.lazyPure fun _ ↦ (capturedCheck log G E R th.arity t).2 th.ctx th.hyps th.concl
      unless ok do throw (IO.userError s!"{name}: a theorem does not check")
      for (i, Γ, Φ, u) in ← log.get do
        let some s := sites[i]? | throw (IO.userError s!"{name}: no site {i}")
        let used := applied s.deriv
        let (rstep, kind, fuel, nr, nr') := reduced s.step used
        let (vs, ts) ← timeNs fun _ ↦ (convCheck G E R th.arity s.step).1 Γ Φ u
        let (vd, td) ← timeNs fun _ ↦ (convCheck G E R th.arity s.deriv).1 Γ Φ u
        let (vr, tr) ← timeNs fun _ ↦ (convCheck G E R th.arity rstep).1 Γ Φ u
        unless vs = vd do throw (IO.userError s!"{name}: site {site + i} rewrites otherwise")
        IO.println s!"{name},{site + i},{kind},{fuel},{nr},{nr'},{nodes s.deriv},{nodes u},\
          {ts},{td},{tr},{decide (vr = vd)}"
      site := site + sites.size
      st := (G, E.push (.language th), R)
    | _, _ =>
      let some st' := z.step st.1 st.2.1 st.2.2
        | throw (IO.userError s!"{name}: a declaration does not check")
      st := st'

/-- The lines of the certificates the search named in {lit}`GEB_STEPCOST_ONLY` writes, named in
the order it writes them, comma-separated, in {lit}`GEB_STEPCOST_CERTS`, the certificates with steps
read from {lit}`<dir>/<search>/<name>.cert`, {lit}`dir` named in {lit}`GEB_STEPCOST_DIR`. -/
def run : IO Unit := do
  let some dir ← IO.getEnv "GEB_STEPCOST_DIR"
    | throw (IO.userError "GEB_STEPCOST_DIR names no directory")
  let some search ← IO.getEnv "GEB_STEPCOST_ONLY"
    | throw (IO.userError "GEB_STEPCOST_ONLY names no search")
  let names := (((← IO.getEnv "GEB_STEPCOST_CERTS").getD search).splitOn ",").filter (· ≠ "")
  IO.println "certificate,site,kind,fuel,rules,reduced_rules,derivation_nodes,term_nodes,\
    step_ns,derivation_ns,reduced_ns,reduced_agrees"
  let mut prior : List String := []
  for name in names do
    measure (System.FilePath.mk dir / search) search name prior
    prior := prior ++ [name]

end GebBench.Prototypes.FreeTopos.StepCost

end
