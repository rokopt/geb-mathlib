/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebTests.Prototypes.FreeTopos.Agreement.Affine
public import GebTests.Prototypes.FreeTopos.Agreement.Combinator
public import GebTests.Prototypes.FreeTopos.Agreement.Conversion
public import GebTests.Prototypes.FreeTopos.Agreement.Derivation
public import GebTests.Prototypes.FreeTopos.Agreement.Load
public import GebTests.Prototypes.FreeTopos.Agreement.Provers
public import GebTests.Prototypes.FreeTopos.Agreement.ProofHoles
public import GebTests.Prototypes.FreeTopos.Agreement.Reader
public import GebTests.Prototypes.FreeTopos.Agreement.Tactics
public import GebTests.Prototypes.FreeTopos.Agreement.Translation

set_option doc.verso true in
/-!
# The metalogic's checker, translation, provers and tactics written in Geb agree with Lean's

The checker of the metalogic written in Geb, {lit}`bootstrap/free-topos/`, loads, and one of its
globals is a function which, at the encodings of constants, entries and declarations, gives the
encoding of what {name}`Geb.FreeTopos.Internal.checkDev` gives at the same inputs: the state after
the development, or nothing where a declaration's proof does not prove it. The two checkers
therefore accept the same developments with the same results, in both directions, at every
input. The translation of the kernel into the internal language written in Geb,
{lit}`bootstrap/free-topos/translation.geb`, is part of the same program, and its translations of
a program's definitions, of a translated program's constants and of a theorem of Gödel's T give
the encodings of what {name}`Geb.FreeTopos.Translation.program`,
{name}`Geb.FreeTopos.Translation.globals` and {name}`Geb.FreeTopos.Translation.thm` give, at every
input. The prover of the internal language written in Geb, {lit}`bootstrap/free-topos/prove.geb`,
is part of the same program too, and each of its entry points, at encoded arguments, rules related
to the normalizer's and provers related to Lean's, gives the encoding of the certificate the Lean
prover ({name}`Geb.FreeTopos.Internal.byNorm` and the provers beside it) constructs, a certificate
of the checker with a step of conversion in which a reduction whose derivation has more nodes than
a bound is named by the step that computes it, so that the two provers prove the same equations
with the same certificates. The tactics
written in Geb,
{lit}`bootstrap/free-topos/tactics.geb`, are part of the same program as well, and each entry point,
at encoded arguments, related rules and related provers, is a prover related to the Lean tactic
({lit}`Geb.FreeTopos.Tactics`) it transcribes. The combinator prover written in Geb,
{lit}`bootstrap/free-topos/combinator.geb`, is part of the same program, and each of its entry
points, at encoded arguments and related states, gives the encoding of the Lean prover's result
({name}`Geb.FreeTopos.Prover.normalize` and the provers beside it), so that the two provers prove
the same equations with the same certificates. The reader's resolution written in Geb,
{lit}`bootstrap/reader.geb`, and the printer of kernel terms written in Geb,
{lit}`bootstrap/printer.geb`, are part of the same program too: the resolution agrees with the Lean
reader's ({name}`Geb.Kernel.resolve`) at every S-expression, the partial printer with the Lean
printer ({name}`Geb.Kernel.printTerm?`) at every term, printing nothing where it prints nothing, and
so the reader written in Geb inverts the printer written in Geb without hypotheses, the Lean
retraction ({name}`Geb.Kernel.resolve_of_printTerm?`) carried across the two agreements. The check
of elementary-affine certificates written in Geb, {lit}`bootstrap/affine.geb`, is part of the same
program, and gives the encoding of what {name}`Geb.Affine.check` gives at every program and
certificate. The conversion checker written in Geb, {lit}`bootstrap/free-topos/conversion.geb`,
with the evaluation at literals, {lit}`bootstrap/free-topos/literals.geb`, and the environment
machine, {lit}`bootstrap/free-topos/machine.geb`, is part of the same program, and at an encoded
certificate none of whose steps names a prepared theorem its results are those of
{name}`Geb.FreeTopos.Internal.convCheck`, the reduction by the machine among its steps; its
check of a development's declarations gives the encoding of what
{name}`Geb.FreeTopos.Internal.checkConvDev` gives; the evaluation's terms are those of
{name}`Geb.FreeTopos.Literals.eval` and its test of readiness
{name}`Geb.FreeTopos.Literals.ready`'s.

Constants are encoded by
{name}`GebTests.Prototypes.FreeTopos.Agreement.Encode.encGlobals`, entries by
{name}`GebTests.Prototypes.FreeTopos.Agreement.Encode.encEntry`, declarations by
{name}`GebTests.Prototypes.FreeTopos.Agreement.Encode.encDecl`, states by
{name}`GebTests.Prototypes.FreeTopos.Agreement.Encode.encState`, translated programs by
{name}`GebTests.Prototypes.FreeTopos.Agreement.Translation.encProgram` and theorems of Gödel's T
by {name}`GebTests.Prototypes.FreeTopos.Agreement.Translation.encGoedelThm`. The proofs compose
the kernel's evaluation of the loading ({lit}`GebTests.Prototypes.FreeTopos.Agreement.Load`) with
the agreement of the program's Lean mirror with the Lean definitions, proved definition by
definition ({name}`GebTests.Prototypes.FreeTopos.Agreement.Derivation.checkDev_eq`,
{name}`GebTests.Prototypes.FreeTopos.Agreement.Translation.program_eq`,
{name}`GebTests.Prototypes.FreeTopos.Agreement.Translation.trGlobals_eq`,
{name}`GebTests.Prototypes.FreeTopos.Agreement.Translation.thm_eq`,
{name}`GebTests.Prototypes.FreeTopos.Agreement.Provers.byNorm_eq` and the prover's other agreements,
{name}`GebTests.Prototypes.FreeTopos.Agreement.Tactics.byAuto_eq` and the tactics' other
agreements, {name}`GebTests.Prototypes.FreeTopos.Agreement.Combinator.normalize_rel` and the
combinator prover's other agreements).

## Main statements

* {lit}`checkDev_agree` — the loaded checker written in Geb decides as the checker in Lean.
* {lit}`checker_agree` — the loaded functions the checker is built from, the partial Horn checker
  of the combinators' certificates, the theory, the inferences and the step of a development,
  compute as Lean's.
* {lit}`translation_agree` — the loaded translation written in Geb translates as the translation
  in Lean.
* {lit}`prover_agree` — the loaded prover written in Geb proves as the prover in Lean.
* {lit}`tactics_agree` — the loaded tactics written in Geb prove as the tactics in Lean.
* {lit}`tacticTerms_agree` — the loaded tactics' functions of terms compute as Lean's.
* {lit}`combinator_agree` — the loaded combinator prover written in Geb proves as the combinator
  prover in Lean.
* {lit}`reader_inverse_agree` — the loaded printer and resolution written in Geb agree with
  Lean's, and the resolution inverts the printer.
* {lit}`affineCheck_agree` — the loaded check of elementary-affine certificates written in Geb
  accepts as the check in Lean does, with the same instances.
* {lit}`machineRun_agree` — the loaded reduction by the environment machine written in Geb is the
  function the emitted Lean binds to it.
* {lit}`proofHoles_agree` — the loaded checker reports the Lean obligations, and a returned
  certificate proves the closed conditional theorem.
* {lit}`conversion_agree` — the loaded conversion checker written in Geb decides as the conversion
  checker in Lean at the certificates none of whose steps names a prepared theorem, and checks a
  development's declarations as the check in Lean; the loaded evaluation at literals evaluates
  and tests its readiness as the evaluation in Lean.

## Tags

metalogic, checker, translation, prover, tactic, combinator, development, agreement, soundness,
completeness
-/

set_option doc.verso true

@[expose] public section

open GebMirror.Metalogic

namespace GebTests.Prototypes.FreeTopos.Agreement

open Geb Geb.Kernel Geb.FreeTopos GebTests.Prototypes.FreeTopos.Agreement.Encode
  GebTests.Prototypes.FreeTopos.Agreement.Load GebTests.Prototypes.FreeTopos.Agreement.Derivation
  GebTests.Prototypes.FreeTopos.Agreement.Translation GebTests.Prototypes.FreeTopos.Agreement.Prove
  GebTests.Prototypes.FreeTopos.Agreement.Provers GebTests.Prototypes.FreeTopos.Agreement.Tactics
  GebTests.Prototypes.FreeTopos.Agreement.Conversion
open Geb.Kernel.ModulesTests (sexpTree)
open GebMirror (metalogic)

/-- The metalogic's checker written in Geb decides as the checker in Lean: its program loads to
globals among which is a function of the check's type that, at encoded constants, entries and
declarations, gives the encoding of the Lean checker's state after the development. -/
theorem checkDev_agree : ∃ G' : List Glob, load metalogic = some G' ∧
    ∃ f : Ty.den checkDevTy, G'[662]? = some ⟨checkDevTy, f⟩ ∧
      ∀ (G : Internal.Globals) (E : Array Internal.Entry) (ds : List Internal.Decl),
        f (encGlobals G) (E.toList.map encEntry) (ds.map encDecl) =
          encOpt ((Internal.checkDev G E ds).map encState) :=
  ⟨_, metalogic.load_globals, «Derivation.checkDev», metalogic_checkDev, checkDev_eq⟩

/-- The functions the checker written in Geb is built from compute as Lean's: the program loads to
globals among which are the sort of a term, the test of its scope, substitution, the partial Horn
checker, the extension of a theory, the theory of an elementary topos, the environment of
definitions, the inferences and the step of a development, each a function of its type
that, at encoded arguments, gives the encoding of what the Lean definition gives, or, for the
checker and the inferences, a value related to it. -/
theorem checker_agree : ∃ G' : List Glob, load metalogic = some G' ∧
    (∃ f : Ty.den ([tList tT, tList tT, tT].foldr tArrow tT),
      G'[42]? = some ⟨[tList tT, tList tT, tT].foldr tArrow tT, f⟩ ∧
      ∀ (S : PartialHorn.Sig) (Γ : List ℕ) (t : Tree),
        f (S.map encOpSig) (Γ.map leaf) t = encOpt ((PartialHorn.sortOf S Γ t).map leaf)) ∧
    (∃ f : Ty.den ([tT, tT].foldr tArrow tT), G'[43]? = some ⟨[tT, tT].foldr tArrow tT, f⟩ ∧
      ∀ (n : ℕ) (t : Tree), f (leaf n) t = ofBool (PartialHorn.Scoped n t)) ∧
    (∃ f : Ty.den ([tList tT, tT].foldr tArrow tT),
      G'[44]? = some ⟨[tList tT, tT].foldr tArrow tT, f⟩ ∧
      ∀ (ts : List Tree) (t : Tree), f ts t = PartialHorn.subst ts t) ∧
    (∃ f : Ty.den pcheckTy, G'[92]? = some ⟨pcheckTy, f⟩ ∧
      ∀ (T : PartialHorn.Theory) (E : Array PartialHorn.Seq) (c : Tree),
        PartialHorn.ChkRel (f (encTheory T) (E.toList.map encSeq) c) (PartialHorn.check T E c)) ∧
    (∃ f : Ty.den ([tT, tList tT].foldr tArrow tT),
      G'[108]? = some ⟨[tT, tList tT].foldr tArrow tT, f⟩ ∧
      ∀ (T : PartialHorn.Theory) (ds : List PartialHorn.Defn),
        f (encTheory T) (ds.map encDefn) = encTheory (T.extendAll ds)) ∧
    (∃ f : Ty.den tT, G'[210]? = some ⟨tT, f⟩ ∧ f = encTheory theory) ∧
    (∃ f : Ty.den listFnTy, G'[249]? = some ⟨listFnTy, f⟩ ∧
      ∀ ds : List PartialHorn.Defn, f (ds.map encDefn) = encExtEnv (ExtEnv.ofDefs ds)) ∧
    (∃ f : Ty.den infersTy, G'[325]? = some ⟨infersTy, f⟩ ∧
      ∀ (E : ExtEnv) (Γ : List ℕ) (H : List PartialHorn.Eqn),
        Infer.InfRel E Γ H (f (encExtEnv E) (Γ.map leaf) (H.map encEqn)) 8) ∧
    (∃ f : Ty.den ([tT, tList tT, tT].foldr tArrow tT),
      G'[660]? = some ⟨[tT, tList tT, tT].foldr tArrow tT, f⟩ ∧
      ∀ (G : Internal.Globals) (E : Array Internal.Entry) (d : Internal.Decl),
        f (encGlobals G) (E.toList.map encEntry) (encDecl d) =
          encOpt ((d.step G E).map encState)) :=
  ⟨_, metalogic.load_globals, ⟨_, metalogic_sortOf, PartialHorn.sortOf_eq⟩,
    ⟨_, metalogic_scoped, PartialHorn.scoped_eq⟩, ⟨_, metalogic_phSubst, PartialHorn.phSubst_eq⟩,
    ⟨_, metalogic_pcheck, PartialHorn.pcheck_eq⟩,
    ⟨_, metalogic_thyExtendAll, PartialHorn.thyExtendAll_eq⟩,
    ⟨_, metalogic_toposTheory, Theory.toposTheory_eq⟩,
    ⟨_, metalogic_envOfDefs, Infer.envOfDefs_eq⟩,
    ⟨_, metalogic_infers, Infer.infers_eq⟩,
    ⟨_, metalogic_declStep, declStep_eq⟩⟩

/-- The translation written in Geb translates as the translation in Lean: its program loads to
globals among which are functions of their types that, at a program's definitions, at encoded
definitions of the language, and at the globals' types and an encoded theorem of Gödel's T, give
the encodings of the Lean translation's program, constants and theorem. -/
theorem translation_agree : ∃ G' : List Glob, load metalogic = some G' ∧
    (∃ f : Ty.den listFnTy, G'[873]? = some ⟨listFnTy, f⟩ ∧
      ∀ ds : List Tree, f ds = encOpt ((Translation.program ds).map encProgram)) ∧
    (∃ f : Ty.den listFnTy, G'[875]? = some ⟨listFnTy, f⟩ ∧
      ∀ defs : List Internal.Defn,
        f (defs.map encLDefn) = encGlobals (Translation.globals defs)) ∧
    (∃ f : Ty.den thmTy, G'[888]? = some ⟨thmTy, f⟩ ∧
      ∀ (gt : List Tree) (a : GoedelT.Thm),
        f gt (GebTests.Prototypes.FreeTopos.Agreement.Translation.encGoedelThm a) =
          encOpt ((Translation.thm gt a).map encThm)) :=
  ⟨_, metalogic.load_globals, ⟨«Translation.program», metalogic_program, program_eq⟩,
    ⟨«Translation.trGlobals», metalogic_trGlobals, trGlobals_eq⟩,
    ⟨«Translation.thm», metalogic_thm, thm_eq⟩⟩

/-- The prover written in Geb proves as the prover in Lean: its program loads to globals among
which are the prover's entry points, each a function of its type. The preparation of encoded
rules, none a prepared theorem, gives rules related to the Lean preparation's; each proof, at
encoded arguments and related rules, is a prover related to the Lean proof; and each prover built
from provers, at related provers, is related to the Lean one. -/
theorem prover_agree : ∃ G' : List Glob, load metalogic = some G' ∧
    (∃ f : Ty.den prepareTy, G'[929]? = some ⟨prepareTy, f⟩ ∧
      ∀ (E : Array Internal.Entry) (rs : List Internal.NormRule),
        (∀ r ∈ rs, ∀ j θ root m k, r ≠ .thmAt j θ root m k) →
          List.Forall₂ RRel (f (E.toList.map encEntry) (rs.map encRule))
            (Internal.prepareRules E rs)) ∧
    (∃ f : Ty.den normTy, G'[991]? = some ⟨normTy, f⟩ ∧
      ∀ G E n rs' rs, List.Forall₂ RRel rs' rs → ∀ fuel,
        PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) rs' (leaf fuel))
          (Internal.byNorm G E n rs fuel)) ∧
    (∃ f : Ty.den normTy, G'[1054]? = some ⟨normTy, f⟩ ∧
      ∀ G E n rs' rs, List.Forall₂ RRel rs' rs → ∀ fuel,
        PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) rs' (leaf fuel))
          (Internal.byNormW G E n rs fuel)) ∧
    (∃ f : Ty.den indTy, G'[993]? = some ⟨indTy, f⟩ ∧
      ∀ G E n kz ks s rs' rs, List.Forall₂ RRel rs' rs → ∀ fuel,
        PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf kz) (leaf ks) (encTerm s) rs'
          (leaf fuel)) (Internal.byNatInd G E n kz ks s rs fuel)) ∧
    (∃ f : Ty.den indTy, G'[994]? = some ⟨indTy, f⟩ ∧
      ∀ G E n kn kc s rs' rs, List.Forall₂ RRel rs' rs → ∀ fuel,
        PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf kn) (leaf kc) (encTerm s) rs'
          (leaf fuel)) (Internal.byListInd G E n kn kc s rs fuel)) ∧
    (∃ f : Ty.den indHypTy, G'[996]? = some ⟨indHypTy, f⟩ ∧
      ∀ G E n kz ks rs' rs, List.Forall₂ RRel rs' rs → ∀ fuel,
        PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf kz) (leaf ks) rs' (leaf fuel))
          (Internal.byNatIndHyp G E n kz ks rs fuel)) ∧
    (∃ f : Ty.den indHypTy, G'[997]? = some ⟨indHypTy, f⟩ ∧
      ∀ G E n kn kc rs' rs, List.Forall₂ RRel rs' rs → ∀ fuel,
        PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf kn) (leaf kc) rs' (leaf fuel))
          (Internal.byListIndHyp G E n kn kc rs fuel)) ∧
    (∃ f : Ty.den roseIndTy, G'[1059]? = some ⟨roseIndTy, f⟩ ∧
      ∀ G E n kn kl kc s rs' rs, List.Forall₂ RRel rs' rs → ∀ fuel Γ t u,
        f (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf kn) (leaf kl) (leaf kc) (encTerm s)
            rs' (leaf fuel) Γ (encTerm t) (encTerm u) =
          encOpt ((Internal.byRoseInd G E n kn kl kc s rs fuel Γ t u).map encConv)) ∧
    (∃ f : Ty.den funExtTy, G'[1056]? = some ⟨funExtTy, f⟩ ∧
      ∀ G n p' p, PRel p' p → PRel (f (encGlobals G) (leaf n) p') (Internal.byFunExt G n p)) ∧
    (∃ f : Ty.den proverFnTy, G'[1057]? = some ⟨proverFnTy, f⟩ ∧
      ∀ kl kr i p' p, PRel p' p →
        PRel (f (leaf kl) (leaf kr) (leaf i) p') (Internal.bySplit kl kr i p)) ∧
    (∃ f : Ty.den listIndWithTy, G'[1058]? = some ⟨listIndWithTy, f⟩ ∧
      ∀ G n kn kc p₀' p₀ p₁' p₁, PRel p₀' p₀ → PRel p₁' p₁ →
        PRel (f (encGlobals G) (leaf n) (leaf kn) (leaf kc) p₀' p₁')
          (Internal.byListIndWith G n kn kc p₀ p₁)) ∧
    (∃ f : Ty.den proverFnTy, G'[1060]? = some ⟨proverFnTy, f⟩ ∧
      ∀ kn kl kc p' p, PRel p' p →
        PRel (f (leaf kn) (leaf kl) (leaf kc) p') (Internal.byRoseIndHyp kn kl kc p)) :=
  ⟨_, metalogic.load_globals,
    ⟨_, metalogic_prepareRules, fun E rs h ↦ prepareRules_eq E rs h⟩,
    ⟨_, metalogic_byNorm, fun G E n _ _ h fuel ↦ byNorm_eq G E n _ _ h fuel⟩,
    ⟨_, metalogic_byNormW, fun G E n _ _ h fuel ↦ byNormW_eq G E n _ _ h fuel⟩,
    ⟨_, metalogic_byNatInd, fun G E n kz ks s _ _ h fuel ↦ byNatInd_eq G E n kz ks s _ _ h fuel⟩,
    ⟨_, metalogic_byListInd, fun G E n kn kc s _ _ h fuel ↦ byListInd_eq G E n kn kc s _ _ h fuel⟩,
    ⟨_, metalogic_byNatIndHyp, fun G E n kz ks _ _ h fuel ↦ byNatIndHyp_eq G E n kz ks _ _ h fuel⟩,
    ⟨_, metalogic_byListIndHyp,
      fun G E n kn kc _ _ h fuel ↦ byListIndHyp_eq G E n kn kc _ _ h fuel⟩,
    ⟨_, metalogic_byRoseInd,
      fun G E n kn kl kc s _ _ h fuel ↦ byRoseInd_eq G E n kn kl kc s _ _ h fuel⟩,
    ⟨_, metalogic_byFunExt, fun G n _ _ h ↦ byFunExt_eq G n _ _ h⟩,
    ⟨_, metalogic_bySplit, fun kl kr i _ _ h ↦ bySplit_eq kl kr i _ _ h⟩,
    ⟨_, metalogic_byListIndWith,
      fun G n kn kc _ _ _ _ h₀ h₁ ↦ byListIndWith_eq G n kn kc _ _ _ _ h₀ h₁⟩,
    ⟨_, metalogic_byRoseIndHyp, fun kn kl kc _ _ h ↦ byRoseIndHyp_eq kn kl kc _ _ h⟩⟩

/-- The tactics written in Geb prove as the tactics in Lean: the program loads to globals among
which are the tactics' entry points, each a function of its type that, at encoded arguments,
related rules, related provers and related provers from rules, is a prover related to the Lean
tactic, and the derivation of a rewriting under a mask is the encoding of Lean's. -/
theorem tactics_agree : ∃ G' : List Glob, load metalogic = some G' ∧
    (∃ f : Ty.den modeTy, G'[1228]? = some ⟨modeTy, f⟩ ∧
      ∀ m G E n rs' rs, List.Forall₂ RRel rs' rs →
        PRel (f (leaf (encDepth m)) (encGlobals G) (E.toList.map encEntry) (leaf n) rs')
          (Tactics.byMode m G E n rs)) ∧
    (∃ f : Ty.den rulesProverTy, G'[1229]? = some ⟨rulesProverTy, f⟩ ∧
      ∀ G E n rs' rs, List.Forall₂ RRel rs' rs →
        PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) rs') (Tactics.byWeak G E n rs)) ∧
    (∃ f : Ty.den nfTy, G'[1230]? = some ⟨nfTy, f⟩ ∧
      ∀ G E n rs' rs, List.Forall₂ RRel rs' rs → ∀ m p' p, PRel p' p →
        PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) rs' (leaf (encDepth m)) p')
          (Tactics.byNF G E n rs m p)) ∧
    (∃ f : Ty.den normHTy, G'[1234]? = some ⟨normHTy, f⟩ ∧
      ∀ G E rs' rs, List.Forall₂ RRel rs' rs →
        PRel (f (encGlobals G) (E.toList.map encEntry) rs') (Tactics.normH G E rs)) ∧
    (∃ f : Ty.den funExtTy, G'[1235]? = some ⟨funExtTy, f⟩ ∧
      ∀ k G p' p, PRel p' p → PRel (f (leaf k) (encGlobals G) p') (Tactics.funExts k G p)) ∧
    (∃ f : Ty.den listIndWeakTy, G'[1236]? = some ⟨listIndWeakTy, f⟩ ∧
      ∀ G E n s rs' rs, List.Forall₂ RRel rs' rs →
        PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) (encTerm s) rs')
          (Tactics.byListIndWeak G E n s rs)) ∧
    (∃ f : Ty.den proverFnTy, G'[1237]? = some ⟨proverFnTy, f⟩ ∧
      ∀ G n s p' p, PRel p' p →
        PRel (f (encGlobals G) (leaf n) (encTerm s) p') (Tactics.byRoseIndWith G n s p)) ∧
    (∃ f : Ty.den splitTy, G'[1239]? = some ⟨splitTy, f⟩ ∧
      ∀ G n i p₀' p₁' p₀ p₁, PRel p₀' p₀ → PRel p₁' p₁ →
        PRel (f (encGlobals G) (leaf n) (leaf i) p₀' p₁') (Tactics.byListSplit G n i p₀ p₁)) ∧
    (∃ f : Ty.den splitTy, G'[1240]? = some ⟨splitTy, f⟩ ∧
      ∀ kl kr i p₀' p₁' p₀ p₁, PRel p₀' p₀ → PRel p₁' p₁ →
        PRel (f (leaf kl) (leaf kr) (leaf i) p₀' p₁') (Tactics.bySplit2 kl kr i p₀ p₁)) ∧
    (∃ f : Ty.den funExtTy, G'[1241]? = some ⟨funExtTy, f⟩ ∧
      ∀ G n p' p, PRel p' p → PRel (f (encGlobals G) (leaf n) p') (Tactics.byListCases G n p)) ∧
    (∃ f : Ty.den twoProverTy, G'[1242]? = some ⟨twoProverTy, f⟩ ∧
      ∀ G n p₀' p₁' p₀ p₁, PRel p₀' p₀ → PRel p₁' p₁ →
        PRel (f (encGlobals G) (leaf n) p₀' p₁') (Tactics.bitsInd G n p₀ p₁)) ∧
    (∃ f : Ty.den funExtTy, G'[1243]? = some ⟨funExtTy, f⟩ ∧
      ∀ G n p' p, PRel p' p → PRel (f (encGlobals G) (leaf n) p') (Tactics.bitsCases G n p)) ∧
    (∃ f : Ty.den byBitsTy, G'[1244]? = some ⟨byBitsTy, f⟩ ∧
      ∀ G p' p, PRel p' p → ∀ d i,
        PRel (f (encGlobals G) p' (leaf d) (leaf i)) (Tactics.byBits G p d i)) ∧
    (∃ f : Ty.den twoProverTy, G'[1245]? = some ⟨twoProverTy, f⟩ ∧
      ∀ G i p' q' p q, PRel p' p → PRel q' q →
        PRel (f (encGlobals G) (leaf i) p' q') (Tactics.byLength3 G i p q)) ∧
    (∃ f : Ty.den weakHypsTy, G'[1254]? = some ⟨weakHypsTy, f⟩ ∧
      ∀ G E n rs' rs, List.Forall₂ RRel rs' rs → ∀ (is : List ℕ) k' k, KRel k' k → ∀ m,
        PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) rs' (is.map leaf) k'
          (leaf (encDepth m))) (Tactics.withWeakHyps G E n rs is k m)) ∧
    (∃ f : Ty.den rulesProverTy, G'[1255]? = some ⟨rulesProverTy, f⟩ ∧
      ∀ G E n rs' rs, List.Forall₂ RRel rs' rs →
        PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) rs')
          (Tactics.byListIndHypWeak G E n rs)) ∧
    (∃ f : Ty.den bitsIndHypTy, G'[1256]? = some ⟨bitsIndHypTy, f⟩ ∧
      ∀ G E rs' rs, List.Forall₂ RRel rs' rs → ∀ m,
        PRel (f (encGlobals G) (E.toList.map encEntry) rs' (leaf (encDepth m)))
          (Tactics.byBitsIndHyp G E rs m)) ∧
    (∃ f : Ty.den instsTy, G'[1260]? = some ⟨instsTy, f⟩ ∧
      ∀ G E n rs' rs, List.Forall₂ RRel rs' rs → ∀ h (αs : List (List Internal.Term)) k' k,
        KRel k' k → ∀ m, PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) rs' (leaf h)
          (αs.map (·.map encTerm)) k' (leaf (encDepth m))) (Tactics.withInsts G E n rs h αs k m)) ∧
    (∃ f : Ty.den childHypsTy, G'[1262]? = some ⟨childHypsTy, f⟩ ∧
      ∀ G E n rs' rs, List.Forall₂ RRel rs' rs → ∀ h (kids : List ℕ)
        (args' : Tree → List (List Tree)) (args : ℕ → List (List Internal.Term)),
        (∀ p, args' (leaf p) = (args p).map (·.map encTerm)) →
        ∀ (k' : List Tree → List Tree → List Tree → Tree → Tree → Tree)
          (k : List ℕ → Internal.Prover), (∀ is : List ℕ, PRel (k' (is.map leaf)) (k is)) →
        PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) rs' (leaf h) (kids.map leaf) args'
          k') (Tactics.withChildHyps G E n rs h kids args k)) ∧
    (∃ f : Ty.den revertTy, G'[1264]? = some ⟨revertTy, f⟩ ∧
      ∀ G n o lb i h pNil' pCons' pNil pCons, PRel pNil' pNil → PRel pCons' pCons →
        PRel (f (encGlobals G) (leaf n) (leaf o) (leaf lb) (leaf i) (leaf h) pNil' pCons')
          (Tactics.revertCase G n o lb i h pNil pCons)) ∧
    (∃ f : Ty.den impITy, G'[1266]? = some ⟨impITy, f⟩ ∧
      ∀ G E o lb p' p, PRel p' p →
        PRel (f (encGlobals G) (E.toList.map encEntry) (leaf o) (leaf lb) p')
          (Tactics.byImpI G E o lb p)) ∧
    (∃ f : Ty.den impElimTy, G'[1267]? = some ⟨impElimTy, f⟩ ∧
      ∀ o lb h (is : List ℕ) k' k, KRel k' k →
        PRel (f (leaf o) (leaf lb) (leaf h) (is.map leaf) k') (Tactics.withImpElim o lb h is k)) ∧
    (∃ f : Ty.den succPredTy, G'[1270]? = some ⟨succPredTy, f⟩ ∧
      ∀ E j p' p, PRel p' p →
        PRel (f (E.toList.map encEntry) (leaf j) p') (Tactics.bySuccPred E j p)) ∧
    (∃ f : Ty.den instsSearchTy, G'[1291]? = some ⟨instsSearchTy, f⟩ ∧
      ∀ m G E n rs' rs, List.Forall₂ RRel rs' rs → ∀ hs,
        PRel (f (leaf (encDepth m)) (encGlobals G) (E.toList.map encEntry) (leaf n) rs' (leaf hs))
          (Tactics.byInsts m G E n rs hs)) ∧
    (∃ f : Ty.den autoTy, G'[1293]? = some ⟨autoTy, f⟩ ∧
      ∀ G E n rs' rs, List.Forall₂ RRel rs' rs → ∀ d m,
        PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) rs' (leaf d) (leaf (encDepth m)))
          (Tactics.byAuto G E n rs d m)) ∧
    (∃ f : Ty.den funExtTy, G'[1314]? = some ⟨funExtTy, f⟩ ∧
      ∀ lk i p' p, PRel p' p → PRel (f (leaf lk) (leaf i) p') (Tactics.byTreeSplit lk i p)) ∧
    (∃ f : Ty.den autoTTy, G'[1316]? = some ⟨autoTTy, f⟩ ∧
      ∀ G E n lk rs' rs, List.Forall₂ RRel rs' rs → ∀ d m,
        PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf lk) rs' (leaf d)
          (leaf (encDepth m))) (Tactics.byAutoT G E n lk rs d m)) ∧
    (∃ f : Ty.den autoCTy, G'[1317]? = some ⟨autoCTy, f⟩ ∧
      ∀ G E n lk rs' rs, List.Forall₂ RRel rs' rs → ∀ d,
        PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf lk) rs' (leaf d))
          (Tactics.byAutoC G E n lk rs d)) ∧
    (∃ f : Ty.den maskRwTy, G'[1321]? = some ⟨maskRwTy, f⟩ ∧
      ∀ a b ab j θ (σ : List Internal.Term) c d x x' z y,
        f a b (leaf ab) (leaf j) θ (σ.map encTerm) (encTerm c) (encTerm d) (encTerm x)
            (encTerm x') (encTerm z) (encTerm y) =
          encConv (Tactics.maskRw a b ab j θ σ c d x x' z y)) ∧
    (∃ f : Ty.den maskSubsTy, G'[1338]? = some ⟨maskSubsTy, f⟩ ∧
      ∀ G E ab cs rs' rs, List.Forall₂ RRel rs' rs → ∀ n p' p, KRel p' p →
        PRel (f (encGlobals G) (E.toList.map encEntry) (leaf ab) (leaf cs) rs' (leaf n) p')
          (Tactics.byMaskSubs G E ab cs rs n p)) ∧
    (∃ f : Ty.den funExtTy, G'[1339]? = some ⟨funExtTy, f⟩ ∧
      ∀ a c p' p, PRel p' p → PRel (f a (encTerm c) p') (Tactics.byGeneralize a c p)) ∧
    (∃ f : Ty.den revertByTy, G'[1340]? = some ⟨revertByTy, f⟩ ∧
      ∀ o lb h p' p, PRel p' p →
        PRel (f (leaf o) (leaf lb) (leaf h) p') (Tactics.byRevert o lb h p)) ∧
    (∃ f : Ty.den labelClashTy, G'[1343]? = some ⟨labelClashTy, f⟩ ∧
      ∀ G E n rs' rs, List.Forall₂ RRel rs' rs → ∀ h,
        PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) rs' (leaf h))
          (Tactics.byLabelClash G E n rs h)) ∧
    (∃ f : Ty.den withMemberTy, G'[1346]? = some ⟨withMemberTy, f⟩ ∧
      ∀ G E n o lb rs' rs, List.Forall₂ RRel rs' rs → ∀ k' k, PRel k' k →
        PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf o) (leaf lb) rs' k')
          (Tactics.withMember G E n o lb rs k)) ∧
    (∃ f : Ty.den refuteMemberTy, G'[1347]? = some ⟨refuteMemberTy, f⟩ ∧
      ∀ G E n o lb rs' rs, List.Forall₂ RRel rs' rs →
        PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf o) (leaf lb) rs')
          (Tactics.refuteMember G E n o lb rs)) ∧
    (∃ f : Ty.den refuteLongerTy, G'[1348]? = some ⟨refuteLongerTy, f⟩ ∧
      ∀ G E n o lb rs' rs, List.Forall₂ RRel rs' rs → ∀ rsS' rsS, List.Forall₂ RRel rsS' rsS →
        ∀ e, PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf o) (leaf lb) rs' rsS'
          (leaf e)) (Tactics.refuteLonger G E n o lb rs rsS e)) ∧
    (∃ f : Ty.den byFixedTy, G'[1350]? = some ⟨byFixedTy, f⟩ ∧
      ∀ G E n o lb rs' rs, List.Forall₂ RRel rs' rs → ∀ rsS' rsS, List.Forall₂ RRel rsS' rsS →
        ∀ a e p' p, PRel p' p → ∀ i,
          PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf o) (leaf lb) rs' rsS'
            (leaf a) (leaf e) p' (leaf i)) (Tactics.byFixed G E n o lb rs rsS a e p i)) ∧
    (∃ f : Ty.den byRestTy, G'[1351]? = some ⟨byRestTy, f⟩ ∧
      ∀ G E n o lb rs' rs, List.Forall₂ RRel rs' rs → ∀ a p' p, PRel p' p → ∀ i,
        PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf o) (leaf lb) rs' (leaf a)
          p' (leaf i)) (Tactics.byRest G E n o lb rs a p i)) ∧
    (∃ f : Ty.den byLabelsTy, G'[1352]? = some ⟨byLabelsTy, f⟩ ∧
      ∀ G p' p, (∀ l c, PRel (p' (leaf l) (leaf c)) (p l c)) → ∀ q' q, PRel q' q →
        ∀ d pos acc w c,
          PRel (f (encGlobals G) p' q' (leaf d) (leaf pos) (leaf acc) (leaf w) (leaf c))
            (Tactics.byLabels G p q d pos acc w c)) ∧
    (∃ f : Ty.den memberCasesTy, G'[1353]? = some ⟨memberCasesTy, f⟩ ∧
      ∀ G o lb lk h i d clause' clause,
        (∀ l c, PRel (clause' (leaf l) (leaf c)) (clause l c)) → ∀ q' q, PRel q' q →
          PRel (f (encGlobals G) (leaf o) (leaf lb) (leaf lk) (leaf h) (leaf i) (leaf d) clause'
            q') (Tactics.byMemberCases G o lb lk h i d clause q)) ∧
    (∃ f : Ty.den machineProverTy, G'[1354]? = some ⟨machineProverTy, f⟩ ∧
      ∀ G E n fuel bound exc kl kc rs' rs, List.Forall₂ RRel rs' rs →
        PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf fuel) (leaf bound)
          (exc.map leaf) (leaf kl) (leaf kc) rs')
          (Tactics.byMachine G E n fuel bound exc kl kc rs)) ∧
    (∃ f : Ty.den literalProverTy, G'[1362]? = some ⟨literalProverTy, f⟩ ∧
      ∀ G E n bound R, PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) (leaf bound)
        (R.map leaf)) (Tactics.byLiterals G E n bound R)) ∧
    (∃ f : Ty.den lazyProverTy, G'[1368]? = some ⟨lazyProverTy, f⟩ ∧
      ∀ G E n rs' rs, List.Forall₂ RRel rs' rs → ∀ fuel,
        PRel (f (encGlobals G) (E.toList.map encEntry) (leaf n) rs' (leaf fuel))
          (Tactics.byLazy G E n rs fuel)) :=
  ⟨_, metalogic.load_globals, ⟨_, metalogic_byMode, byMode_eq⟩, ⟨_, metalogic_byWeak, byWeak_eq⟩,
    ⟨_, metalogic_byNF, byNF_eq⟩, ⟨_, metalogic_normH, normH_eq⟩,
    ⟨_, metalogic_funExts, funExts_eq⟩, ⟨_, metalogic_byListIndWeak, byListIndWeak_eq⟩,
    ⟨_, metalogic_byRoseIndWith, byRoseIndWith_eq⟩, ⟨_, metalogic_byListSplit, byListSplit_eq⟩,
    ⟨_, metalogic_bySplit2, bySplit2_eq⟩, ⟨_, metalogic_byListCases, byListCases_eq⟩,
    ⟨_, metalogic_bitsInd, bitsInd_eq⟩, ⟨_, metalogic_bitsCases, bitsCases_eq⟩,
    ⟨_, metalogic_byBits, byBits_eq⟩, ⟨_, metalogic_byLength3, byLength3_eq⟩,
    ⟨_, metalogic_withWeakHyps, withWeakHyps_eq⟩,
    ⟨_, metalogic_byListIndHypWeak, byListIndHypWeak_eq⟩,
    ⟨_, metalogic_byBitsIndHyp, byBitsIndHyp_eq⟩, ⟨_, metalogic_withInsts, withInsts_eq⟩,
    ⟨_, metalogic_withChildHyps, withChildHyps_eq⟩, ⟨_, metalogic_revertCase, revertCase_eq⟩,
    ⟨_, metalogic_byImpI, byImpI_eq⟩, ⟨_, metalogic_withImpElim, withImpElim_eq⟩,
    ⟨_, metalogic_bySuccPred, bySuccPred_eq⟩, ⟨_, metalogic_byInsts, byInsts_eq⟩,
    ⟨_, metalogic_byAuto, byAuto_eq⟩, ⟨_, metalogic_byTreeSplit, byTreeSplit_eq⟩,
    ⟨_, metalogic_byAutoT, byAutoT_eq⟩, ⟨_, metalogic_byAutoC, byAutoC_eq⟩,
    ⟨_, metalogic_maskRw, maskRw_eq⟩, ⟨_, metalogic_byMaskSubs, byMaskSubs_eq⟩,
    ⟨_, metalogic_byGeneralize, byGeneralize_eq⟩, ⟨_, metalogic_byRevert, byRevert_eq⟩,
    ⟨_, metalogic_byLabelClash, byLabelClash_eq⟩,
    ⟨_, metalogic_withMember, fun G E n o lb _ _ hrs _ _ hk ↦
      withMember_eq G E n o lb _ _ hrs _ _ hk⟩,
    ⟨_, metalogic_refuteMember, refuteMember_eq⟩,
    ⟨_, metalogic_refuteLonger, fun G E n o lb _ _ hrs _ _ hrsS e ↦
      refuteLonger_eq G E n o lb _ _ hrs _ _ hrsS e⟩,
    ⟨_, metalogic_byFixed, fun G E n o lb _ _ hrs _ _ hrsS a e _ _ hp i ↦
      byFixed_eq G E n o lb _ _ hrs _ _ hrsS a e _ _ hp i⟩,
    ⟨_, metalogic_byRest, fun G E n o lb _ _ hrs a _ _ hp i ↦
      byRest_eq G E n o lb _ _ hrs a _ _ hp i⟩,
    ⟨_, metalogic_byLabels, fun G _ _ hp _ _ hq d pos acc w c ↦
      byLabels_eq G _ _ hp _ _ hq d pos acc w c⟩,
    ⟨_, metalogic_byMemberCases, fun G o lb lk h i d _ _ hc _ _ hq ↦
      byMemberCases_eq G o lb lk h i d _ _ hc _ _ hq⟩, ⟨_, metalogic_byMachine, byMachine_eq⟩,
    ⟨_, metalogic_byLiterals, byLiterals_eq⟩, ⟨_, metalogic_byLazy, byLazy_eq⟩⟩

/-- The tactics' functions of terms written in Geb compute as Lean's: the program loads to globals
among which are the subterms of a term outside binders and folds' starts and steps, the variable a
weak normal form is stuck on, with and without folded conditionals' tests, the test that a term
mentions a variable, the matchings of an abstraction's body, the parts of a conditional, the
applications of a definition, the unfolding of a tree, the rewriting back from a tree's unfolding
and the abstraction of a term's occurrences, each a function of its type that, at encoded
arguments and related predicates on variables, gives the encoding of what the Lean definition
gives. -/
theorem tacticTerms_agree : ∃ G' : List Glob, load metalogic = some G' ∧
    (∃ f : Ty.den ([tT].foldr tArrow (tList tT)),
      G'[1274]? = some ⟨[tT].foldr tArrow (tList tT), f⟩ ∧
      ∀ t, f (encTerm t) = (Tactics.openSubterms t).map encTerm) ∧
    (∃ f : Ty.den ([tArrow tT tT, tT].foldr tArrow tT),
      G'[1279]? = some ⟨[tArrow tT tT, tT].foldr tArrow tT, f⟩ ∧
      ∀ skip' skip, SkipRel skip' skip → ∀ t,
        f skip' (encTerm t) = encOpt ((Tactics.stuckVar skip t).map leaf)) ∧
    (∃ f : Ty.den ([tT, tT].foldr tArrow tT), G'[1280]? = some ⟨[tT, tT].foldr tArrow tT, f⟩ ∧
      ∀ t i, f (encTerm t) (leaf i) = ofBool (Tactics.mentions t i)) ∧
    (∃ f : Ty.den ([tT, tT, tT].foldr tArrow (tList (tList tT))),
      G'[1283]? = some ⟨[tT, tT, tT].foldr tArrow (tList (tList tT)), f⟩ ∧
      ∀ body k t,
        f (encTerm body) (leaf k) (encTerm t) = (Tactics.matchesOf body k t).map (·.map encTerm)) ∧
    (∃ f : Ty.den ([tT].foldr tArrow tT), G'[1298]? = some ⟨[tT].foldr tArrow tT, f⟩ ∧
      ∀ w, f (encTerm w) = encOpt ((Tactics.condParts w).map encCond)) ∧
    (∃ f : Ty.den ([tArrow tT tT, tT].foldr tArrow tT),
      G'[1300]? = some ⟨[tArrow tT tT, tT].foldr tArrow tT, f⟩ ∧
      ∀ skip' skip, SkipRel skip' skip → ∀ t,
        f skip' (encTerm t) = encOpt ((Tactics.stuckVarC skip t).map leaf)) ∧
    (∃ f : Ty.den ([tT, tT].foldr tArrow (tList tT)),
      G'[1302]? = some ⟨[tT, tT].foldr tArrow (tList tT), f⟩ ∧
      ∀ k t, f (leaf k) (encTerm t) = (Tactics.appsOf k t).map encTerm) ∧
    (∃ f : Ty.den ([tT].foldr tArrow tT), G'[1309]? = some ⟨[tT].foldr tArrow tT, f⟩ ∧
      ∀ t, f (encTerm t) = encTerm (Tactics.unnodeU t)) ∧
    (∃ f : Ty.den ([tT, tT, tT, tT].foldr tArrow tT),
      G'[1313]? = some ⟨[tT, tT, tT, tT].foldr tArrow tT, f⟩ ∧
      ∀ lk i t d,
        f (leaf lk) (leaf i) (encTerm t) (leaf d) = encConv (Tactics.occRewrite lk i t d)) ∧
    (∃ f : Ty.den ([tT, tT, tT].foldr tArrow tT),
      G'[1319]? = some ⟨[tT, tT, tT].foldr tArrow tT, f⟩ ∧
      ∀ b x y, f b (encTerm x) (encTerm y) = encTerm (Tactics.abstractTerm b x y)) ∧
    (∃ f : Ty.den ([tT].foldr tArrow tT), G'[1345]? = some ⟨[tT].foldr tArrow tT, f⟩ ∧
      ∀ t, f (encTerm t) = encOpt ((Tactics.stuckLength t).map encTerm)) :=
  ⟨_, metalogic.load_globals, ⟨_, metalogic_openSubterms, openSubterms_eq⟩,
    ⟨_, metalogic_stuckVar, fun _ _ h t ↦ stuckVar_eq _ _ h t⟩,
    ⟨_, metalogic_mentions, mentions_eq⟩, ⟨_, metalogic_matchesOf, matchesOf_eq⟩,
    ⟨_, metalogic_condParts, condParts_eq⟩,
    ⟨_, metalogic_stuckVarC, fun _ _ h t ↦ stuckVarC_eq _ _ h t⟩,
    ⟨_, metalogic_appsOf, appsOf_eq⟩, ⟨_, metalogic_unnodeU, unnodeU_eq⟩,
    ⟨_, metalogic_occRewrite, occRewrite_eq⟩, ⟨_, metalogic_abstractTerm, abstractTerm_eq⟩,
    ⟨_, metalogic_stuckLength, stuckLength_eq⟩⟩

set_option maxRecDepth 100000 in
/-- The combinator prover written in Geb proves as the combinator prover in Lean: the program
loads to globals among which are the prover's entry points, each a function of its type that, at
encoded arguments and related states, gives the encoding of the Lean prover's result, and the
library written in Geb and its rules are the encodings of the Lean library and its rules. -/
theorem combinator_agree : ∃ G' : List Glob, load metalogic = some G' ∧
    (∃ f : Ty.den termPMTy, G'[1538]? = some ⟨termPMTy, f⟩ ∧
      ∀ t, Combinator.PMRel Combinator.encTy (f t) (Prover.typeTerm t)) ∧
    (∃ f : Ty.den rulesPMTy, G'[1604]? = some ⟨rulesPMTy, f⟩ ∧
      ∀ rules t, Combinator.PMRel encPair (f (rules.map encRw) t) (Prover.normalize rules t)) ∧
    (∃ f : Ty.den instPMTy, G'[1614]? = some ⟨instPMTy, f⟩ ∧
      ∀ s σ, Combinator.PMRel Combinator.encEqC (f (encSrc s) σ) (Prover.inst s σ)) ∧
    (∃ f : Ty.den termPMTy, G'[1616]? = some ⟨termPMTy, f⟩ ∧
      ∀ t, Combinator.PMRel encPair (f t) (Prover.etaExpand t)) ∧
    (∃ f : Ty.den treeFnTy, G'[1619]? = some ⟨treeFnTy, f⟩ ∧
      ∀ i, f (leaf i) = encRw (Prover.deltaRule i)) ∧
    (∃ f : Ty.den rulesPMTy, G'[1622]? = some ⟨rulesPMTy, f⟩ ∧
      ∀ rules q, Combinator.PMRel id (f (rules.map encRw) (encEqn q)) (Prover.byNorm rules q)) ∧
    (∃ f : Ty.den proveSeqTy, G'[1628]? = some ⟨proveSeqTy, f⟩ ∧
      ∀ a m' m, Combinator.PMRel id m' m → ∀ defs infer dev,
        f (encSeq a) m' (defs.map encDefn) (ofBool infer) (dev.map encDevEntry) =
          encOpt ((Prover.proveSeq a m defs infer dev).map Combinator.encIdxDev)) ∧
    (∃ f : Ty.den normalizeThmTy, G'[1629]? = some ⟨normalizeThmTy, f⟩ ∧
      ∀ rules j defs infer dev,
        f (rules.map encRw) (leaf j) (defs.map encDefn) (ofBool infer) (dev.map encDevEntry) =
          encOpt ((Prover.normalizeThm rules j defs infer dev).map Combinator.encIdxDev)) ∧
    (∃ f : Ty.den instByTy, G'[1631]? = some ⟨instByTy, f⟩ ∧
      ∀ rules s σ, Combinator.PMRel Combinator.encEqC (f (rules.map encRw) (encSrc s) σ)
        (Prover.instBy rules s σ)) ∧
    (∃ f : Ty.den natIndPMTy, G'[1637]? = some ⟨natIndPMTy, f⟩ ∧
      ∀ rules z s q, Combinator.PMRel id (f (rules.map encRw) z s (encEqn q))
        (Prover.byNatInduction rules z s q)) ∧
    (∃ f : Ty.den listIndPMTy, G'[1638]? = some ⟨listIndPMTy, f⟩ ∧
      ∀ rules a z s q, Combinator.PMRel id (f (rules.map encRw) a z s (encEqn q))
        (Prover.byListInduction rules a z s q)) ∧
    (∃ f : Ty.den listIndPMTy, G'[1639]? = some ⟨listIndPMTy, f⟩ ∧
      ∀ rules a z s q, Combinator.PMRel id (f (rules.map encRw) a z s (encEqn q))
        (Prover.byListParamInduction rules a z s q)) ∧
    (∃ f : Ty.den treeFnTy, G'[1663]? = some ⟨treeFnTy, f⟩ ∧
      ∀ infer, f (ofBool infer) = encLib (Prover.libraryWith infer)) ∧
    (∃ f : Ty.den libRulesTy, G'[1667]? = some ⟨libRulesTy, f⟩ ∧
      ∀ i, f (encIdx i) = (Prover.rules i).map encRw) :=
  ⟨_, metalogic.load_globals, ⟨_, metalogic_typeTerm, Combinator.typeTerm_rel⟩,
    ⟨_, metalogic_pNormalize, Combinator.normalize_rel⟩,
    ⟨_, metalogic_pInst, Combinator.inst_rel⟩, ⟨_, metalogic_etaExpand, Combinator.etaExpand_rel⟩,
    ⟨_, metalogic_deltaRule, Combinator.deltaRule_eq⟩,
    ⟨_, metalogic_pByNorm, Combinator.byNorm_rel⟩,
    ⟨_, metalogic_proveSeq, Combinator.proveSeq_eq⟩,
    ⟨_, metalogic_normalizeThm, Combinator.normalizeThm_eq⟩,
    ⟨_, metalogic_instBy, Combinator.instBy_rel⟩,
    ⟨_, metalogic_byNatInduction, Combinator.byNatInduction_rel⟩,
    ⟨_, metalogic_byListInduction, Combinator.byListInduction_rel⟩,
    ⟨_, metalogic_byListParamInduction, Combinator.byListParamInduction_rel⟩,
    ⟨_, metalogic_libraryWith, Combinator.libraryWith_eq⟩,
    ⟨_, metalogic_libRules, Combinator.libRules_eq⟩⟩

/-- The reader written in Geb inverts the printer written in Geb: the program loads to globals
among which are the partial printer of kernel terms and the reader's resolution with no type
abbreviations, at their types; the printer gives the encoding of what the Lean printer gives at
every term, names of definitions and depth; the resolution, at encoded names of definitions and
names in scope, gives the encoding of the Lean reader's resolution of every S-expression; and
whatever the printer writes for a term under binders to a depth resolves, in the scope of those
binders, to the term. -/
theorem reader_inverse_agree : ∃ G' : List Glob, load metalogic = some G' ∧
    ∃ pr : Ty.den printTermTy, G'[1795]? = some ⟨printTermTy, pr⟩ ∧
    ∃ rb : Ty.den readBackTy, G'[1785]? = some ⟨readBackTy, rb⟩ ∧
      (∀ (defs : List (List Char)) (t : Tree) (d : ℕ),
        pr (defs.map nameTree) t (leaf d) = encOpt ((printTerm? defs t d).map sexpTree)) ∧
      (∀ (defs : List (List Char)) (e : SExp) (scope : List (List Char)),
        rb (defs.map nameTree) (sexpTree e) (scope.map nameTree) =
          encOpt (resolve [] defs e scope)) ∧
      (∀ (defs : List (List Char)) (t : Tree) (d : ℕ) (e : Tree),
        pr (defs.map nameTree) t (leaf d) = encOpt (some e) →
          rb (defs.map nameTree) e ((scopeOf d).map nameTree) = encOpt (some t)) :=
  ⟨_, metalogic.load_globals, «Printer.printTermOpt», metalogic_printTermOpt, «Printer.readBack»,
    metalogic_readBack, Reader.printTermOpt_eq, Reader.readBack_eq,
    Reader.readBack_printTermOpt_eq⟩

/-- The check of elementary-affine certificates written in Geb agrees with the check in Lean: the
program loads to globals among which is a function of the check's type that, at a program's terms
and a certificate, gives the encoding of what {name}`Geb.Affine.check` gives. -/
theorem affineCheck_agree : ∃ G' : List Glob, load metalogic = some G' ∧
    ∃ f : Ty.den affineCheckTy, G'[1863]? = some ⟨affineCheckTy, f⟩ ∧
      ∀ (prog : List Tree) (cert : Tree),
        f prog cert =
          encOpt ((Geb.Affine.check prog cert).map fun E ↦
            RoseTree.node 0 (E.map Affine.encInst)) :=
  ⟨_, metalogic.load_globals, «Affine.check», metalogic_affineCheck, Affine.check_eq⟩

/-- The conversion checker written in Geb decides as the conversion checker in Lean, and the
evaluation at literals written in Geb evaluates as the evaluation in Lean: the program loads to
globals among which are the conversion checker, its test that a certificate proves a theorem, its
check of a development's declarations, the term of a term's value by the evaluation and the
evaluation's test of readiness, each a function of its type. At encoded constants, entries,
indices at which the evaluation is ready and a certificate none of whose steps names a prepared
theorem, the checker's rewriting and proving are those of the checker in Lean, the reduction by
the environment machine among its steps, and its test of a theorem the test in Lean; at encoded
declarations whose certificates are such, its check of a development gives the encoding of the
state the check in Lean gives; the evaluation gives the encoded term of the value the evaluation
in Lean gives, and its test of readiness the test in Lean. -/
theorem conversion_agree : ∃ G' : List Glob, load metalogic = some G' ∧
    (∃ f : Ty.den convCheckTy, G'[1201]? = some ⟨convCheckTy, f⟩ ∧
      ∀ (G : Internal.Globals) (E : Array Internal.Entry) (R : List ℕ) (n : ℕ)
        (d : Internal.ConvDeriv), Plain d →
          DRel (f (encGlobals G) (E.toList.map encEntry) (R.map leaf) (leaf n) (encConv d))
            (Internal.convCheck G E R n d)) ∧
    (∃ f : Ty.den thmConvChecksTy, G'[1202]? = some ⟨thmConvChecksTy, f⟩ ∧
      ∀ (G : Internal.Globals) (E : Array Internal.Entry) (R : List ℕ) (a : Internal.Thm)
        (d : Internal.ConvDeriv), Plain d →
          f (encGlobals G) (E.toList.map encEntry) (R.map leaf) (encThm a) (encConv d) =
            ofBool (a.convChecks G E R d)) ∧
    (∃ f : Ty.den checkConvDevTy, G'[1215]? = some ⟨checkConvDevTy, f⟩ ∧
      ∀ (G : Internal.Globals) (E : Array Internal.Entry) (ds : List Internal.ConvDecl),
        (∀ d ∈ ds, DeclPlain d) →
          f (encGlobals G) (E.toList.map encEntry) (ds.map encConvDecl) =
            encOpt ((Internal.checkConvDev G E ds).map encConvState)) ∧
    (∃ f : Ty.den litEvalTy, G'[1086]? = some ⟨litEvalTy, f⟩ ∧
      ∀ t : Internal.Term,
        f (encTerm t) = encOpt ((Geb.FreeTopos.Literals.eval t).map fun v ↦ encTerm v.term)) ∧
    (∃ f : Ty.den readyTy, G'[1125]? = some ⟨readyTy, f⟩ ∧
      ∀ (G : Internal.Globals) (E : Array Internal.Entry) (j : ℕ),
        f (encGlobals G) (E.toList.map encEntry) (leaf j) =
          ofBool (Geb.FreeTopos.Literals.ready G E j)) :=
  ⟨_, metalogic.load_globals,
    ⟨«Conversion.convCheck», metalogic_convCheck, fun G E R n d hd ↦ convCheck_eq G E R n d hd⟩,
    ⟨«Conversion.thmConvChecks», metalogic_thmConvChecks,
      fun G E R a d hd ↦ thmConvChecks_eq G E R a d hd⟩,
    ⟨«Conversion.checkConvDev», metalogic_checkConvDev,
      fun G E ds hds ↦ checkConvDev_eq G E ds hds⟩,
    ⟨«Literals.litEval», metalogic_litEval, Literals.litEval_eq⟩,
    ⟨«Literals.ready», metalogic_ready, Literals.ready_eq⟩⟩

/-- The reduction by the environment machine written in Geb is the function the Lean the compiler
emits binds to it: the program loads to globals among which is the reduction at the data of a
step, a function of its type, which the acceleration by the machine in Lean leaves as it is at
every argument, and which is the function compiled code runs in its place. -/
theorem machineRun_agree : ∃ G' : List Glob, load metalogic = some G' ∧
    ∃ f : Ty.den machineRunTy, G'[1198]? = some ⟨machineRunTy, f⟩ ∧
      Internal.Accelerate.machineRun f = f ∧ «Conversion.machineRun$accel» = f :=
  ⟨_, metalogic.load_globals, «Conversion.machineRun», metalogic_machineRun,
    Internal.Accelerate.machineRun_eq machineRun_agrees, machineRun_accel⟩

/-- The loaded proof-hole checker reports the Lean checker's sequents. Its translator returns
certificates of the closed conditional theorem in the original conversion environment. -/
theorem proofHoles_agree {α : Type} (G : Internal.Globals) (E : Array Internal.Entry) (R : List ℕ)
    (e : α → Tree) (g : α → Internal.Thm) (decl : Tree → Tree)
    (hg : ∀ h, decl (e h) = encThm (g h)) :
    ∃ gl : List Glob, load metalogic = some gl ∧
      (∃ f : Ty.den checkSketchTy, gl[1877]? = some ⟨checkSketchTy, f⟩ ∧
        ∀ a d, ProofHoles.PlainSketch d →
          f (encGlobals G) (E.toList.map encEntry) (R.map leaf) decl (encThm a)
            (ProofHoles.encSketch e d) = encOpt ((Internal.ProofHoles.check G E R g a d).map
              fun hs ↦ RoseTree.node 0 (hs.map fun (h, b) ↦ encPair (e h, encThm b)))) ∧
      (∃ f : Ty.den certifySketchTy, gl[2026]? = some ⟨certifySketchTy, f⟩ ∧
        ∀ o j a d c, Plain c →
          f (encGlobals G) (E.toList.map encEntry) (R.map leaf) (leaf o) (leaf j) decl (encThm a)
            (ProofHoles.encSketch e d) = encOpt (some (encConv c)) →
              (Internal.ProofHoles.Closed.conditional o g a d).convChecks G E R c = true) :=
  ⟨_, metalogic.load_globals,
    ⟨_, metalogic_checkSketch, ProofHoles.checkSketch_eq G E R e g decl hg⟩,
    ⟨_, metalogic_certifySketch, ProofHoles.convChecks_of_certify G E R e g decl hg⟩⟩

end GebTests.Prototypes.FreeTopos.Agreement

end
