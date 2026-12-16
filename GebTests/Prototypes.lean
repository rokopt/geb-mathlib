/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module -- shake: keep-all

import GebTests.Prototypes.Affine.Decoration
import GebTests.Prototypes.AxiomLinter
import GebTests.Prototypes.AxiomLinterClassicalFixture
import GebTests.Prototypes.BitStream.Oitavem
import GebTests.Prototypes.BitStream.WConstruction
import GebTests.Prototypes.Bootstrap
import GebTests.Prototypes.CanonicalSExpr
import GebTests.Prototypes.CheckMirror
import GebTests.Prototypes.Computability
import GebTests.Prototypes.ConcreteSyntax
import GebTests.Prototypes.Definition
import GebTests.Prototypes.EvalMirror
import GebTests.Prototypes.FamBoundary
import GebTests.Prototypes.FinCardUniverse
import GebTests.Prototypes.FiniteChoice
import GebTests.Prototypes.FreeLCCC
import GebTests.Prototypes.FreeTopos
import GebTests.Prototypes.FreeTopos.Agreement
import GebTests.Prototypes.FreeTopos.Benchmark
import GebTests.Prototypes.FreeTopos.Certificates
import GebTests.Prototypes.FreeTopos.Certified
import GebTests.Prototypes.FreeTopos.ConversionMirror
import GebTests.Prototypes.FreeTopos.ProofHolesMirror
import GebTests.Prototypes.FreeTopos.Expansion
import GebTests.Prototypes.FreeTopos.Graphs
import GebTests.Prototypes.FreeTopos.Internal
import GebTests.Prototypes.FreeTopos.InternalBenchmark
import GebTests.Prototypes.FreeTopos.InternalCitations
import GebTests.Prototypes.FreeTopos.InternalCompleteness
import GebTests.Prototypes.FreeTopos.InternalConstants
import GebTests.Prototypes.FreeTopos.InternalConversion
import GebTests.Prototypes.FreeTopos.InternalCoproducts
import GebTests.Prototypes.FreeTopos.InternalDerivation
import GebTests.Prototypes.FreeTopos.InternalHoles
import GebTests.Prototypes.FreeTopos.InternalHolesClosed
import GebTests.Prototypes.FreeTopos.InternalHolesConditional
import GebTests.Prototypes.FreeTopos.InternalHolesSequent
import GebTests.Prototypes.FreeTopos.InternalLogic
import GebTests.Prototypes.FreeTopos.InternalLogicMirror
import GebTests.Prototypes.FreeTopos.InternalQuotients
import GebTests.Prototypes.FreeTopos.InternalRoseTrees
import GebTests.Prototypes.FreeTopos.Literals
import GebTests.Prototypes.FreeTopos.Lazy
import GebTests.Prototypes.FreeTopos.Machine
import GebTests.Prototypes.FreeTopos.Normalization
import GebTests.Prototypes.FreeTopos.NormalizationBase
import GebTests.Prototypes.FreeTopos.NormalizationConst
import GebTests.Prototypes.FreeTopos.NormalizationRel
import GebTests.Prototypes.FreeTopos.Prover
import GebTests.Prototypes.FreeTopos.Stored
import GebTests.Prototypes.FreeTopos.StoredWriter
import GebTests.Prototypes.FreeTopos.Substitution
import GebTests.Prototypes.FreeTopos.Translation
import GebTests.Prototypes.FreeTopos.TranslationProofs
import GebTests.Prototypes.FreeTopos.TranslationSources
import GebTests.Prototypes.FreeTopos.TreeCases
import GebTests.Prototypes.FreeTopos.Weakening
import GebTests.Prototypes.InteractionNet
import GebTests.Prototypes.Kernel
import GebTests.Prototypes.Kernel.Chains
import GebTests.Prototypes.Kernel.Document
import GebTests.Prototypes.Kernel.Holes
import GebTests.Prototypes.Kernel.Durable
import GebTests.Prototypes.Kernel.Markup
import GebTests.Prototypes.Kernel.MarkupVerso
import GebTests.Prototypes.Kernel.Eval
import GebTests.Prototypes.Kernel.Blake3Mirror
import GebTests.Prototypes.Kernel.Identity
import GebTests.Prototypes.Kernel.InstancesMirror
import GebTests.Prototypes.Kernel.StateMirror
import GebTests.Prototypes.Kernel.DeclMirror
import GebTests.Prototypes.Kernel.ImportMirror
import GebTests.Prototypes.Kernel.StepMirror
import GebTests.Prototypes.Kernel.Modules
import GebTests.Prototypes.Kernel.ModulesMirror
import GebTests.Prototypes.Kernel.Printer
import GebTests.Prototypes.Kernel.Requests
import GebTests.Prototypes.Kernel.SExpTree
import GebTests.Prototypes.Kernel.SerializeMirror
import GebTests.Prototypes.Kernel.SourceAnnotation
import GebTests.Prototypes.Kernel.Strict
import GebTests.Prototypes.Kernel.TrieMirror
import GebTests.Prototypes.LF
import GebTests.Prototypes.LF.Adequacy
import GebTests.Prototypes.LF.Development
import GebTests.Prototypes.LF.Proofs
import GebTests.Prototypes.LF.Topos
import GebTests.Prototypes.LargeIR
import GebTests.Prototypes.MType
import GebTests.Prototypes.ParanaturalRank
import GebTests.Prototypes.PHOAS
import GebTests.Prototypes.PresheafIRUniv
import GebTests.Prototypes.ProgramCommand
import GebTests.Prototypes.PresheafUniverse
import GebTests.Prototypes.QuotientPRA
import GebTests.Prototypes.ReadableSExpr
import GebTests.Prototypes.RelSeparation
import GebTests.Prototypes.RoseTree
import GebTests.Prototypes.SuccinctTree
import GebTests.Prototypes.Typechecker
import GebTests.Prototypes.Typechecker.Instances
import GebTests.Prototypes.Typechecker.Oitavem
import GebTests.Prototypes.UniverseVariance
import GebTests.Prototypes.SExprIO
import GebTests.Prototypes.Serializer
import GebTests.Prototypes.Stage0
import GebTests.Prototypes.Stage1

/-!
# GebTests.Prototypes — tests for prototype content
-/
