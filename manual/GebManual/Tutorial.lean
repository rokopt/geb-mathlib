/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import VersoManual
public import GebManual.Tutorial.Install
public import GebManual.Tutorial.FirstProgram
public import GebManual.Tutorial.Trees
public import GebManual.Tutorial.Definitions
public import GebManual.Tutorial.Lists
public import GebManual.Tutorial.Datatypes
public import GebManual.Tutorial.Modules
public import GebManual.Tutorial.Documentation
public import GebManual.Tutorial.Holes
public import GebManual.Tutorial.Requests
public import GebManual.Tutorial.Proofs
public import GebManual.Tutorial.Editors
public import GebManual.Tutorial.Keeping
public import GebManual.Tutorial.Solutions

/-! # The tutorial

The tutorial part of the manual: the installation of Geb's tools, the language in the order of
an introduction to a programming language, and the tools of a development, a chapter to a topic.
-/

open Verso.Genre Manual

#doc (Manual) "Tutorial" =>
%%%
tag := "tutorial"
%%%

This part introduces Geb by programs. Its chapters follow the order of an introduction to a
programming language: the installation of the tools, a first program, the values and types,
definitions and functions, lists, datatypes, modules, and then the tools of a development, which
check documentation, report and fill holes, run programs that read and write files, prove
theorems about programs, edit sources, and keep a development reproducible.

Every program the tutorial shows lies under `examples/tutorial/` in the Geb repository. The
manual compiles each as it builds, evaluates the examples of its notes, and proves the theorems
of its proof documents, so that a listing that the manual shows is a program that the release of
the same revision accepts. The chapters end with exercises. An exercise is checked by writing
its definition with the examples that the exercise states in a note, and compiling the program
({ref "tutorial-first-program"}[A first program]). The solutions of those that ask for a
definition or a theorem are in `examples/tutorial/Exercises.geb` and
`examples/tutorial/Exercises.proofs.geb`, whose examples and theorems the manual checks in the
same way ({ref "tutorial-solutions"}[Solutions]).

The chapters after this part are reference. The language's forms are specified in the bootstrap
chapter ({ref "bootstrap"}[Bootstrapping Geb]), the authoring of proofs in
{ref "first-authoring"}[Writing a first Geb development], and the shared library in
{ref "library"}[The Geb library].

{include 0 GebManual.Tutorial.Install}

{include 0 GebManual.Tutorial.FirstProgram}

{include 0 GebManual.Tutorial.Trees}

{include 0 GebManual.Tutorial.Definitions}

{include 0 GebManual.Tutorial.Lists}

{include 0 GebManual.Tutorial.Datatypes}

{include 0 GebManual.Tutorial.Modules}

{include 0 GebManual.Tutorial.Documentation}

{include 0 GebManual.Tutorial.Holes}

{include 0 GebManual.Tutorial.Requests}

{include 0 GebManual.Tutorial.Proofs}

{include 0 GebManual.Tutorial.Editors}

{include 0 GebManual.Tutorial.Keeping}

{include 0 GebManual.Tutorial.Solutions}
