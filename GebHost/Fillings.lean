/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebHost.Navigation

set_option doc.verso true

/-!
# Bounded search for local fillings of datatype holes

The search chooses one visible variable for each named hole. A choice must have the target type
at every occurrence, including the opaque instance of a generic declaration. Each trial fills
all the holes together, compiles the program and checks its examples. The result describes
edits to the input revision. The search writes no source files.

## Main definitions

* {lit}`choices` — intersect the candidate names at repeated occurrences.
* {lit}`suggest` — check up to the given number of complete assignments.

## Tags

datatype language, typed holes, bounded search, examples
-/

open Geb Geb.Kernel Geb.Kernel.Document

public section

namespace GebHost.Fillings

/-- A datatype hole with its location in the written program. -/
abbrev Site := DatatypeTyping.Hole × String × Locate.Span

/-- Candidate local names for each hole, common to every occurrence and instance. -/
def choices (sites : List Site) : List (String × List String) :=
  (sites.map (·.1.name)).eraseDups.map fun name ↦
    let contexts := (sites.filter (·.1.name == name)).map (·.1.candidates)
    (name, (contexts.head?.getD []).filter fun n ↦ contexts.all (·.contains n))

/-- Index the joint assignments without materializing their product. The first hole varies
fastest. An empty set of choices or an index past the last assignment gives no candidate. -/
def assignment (options : List (String × List String)) (index : Nat) :
    Option (List (String × String)) := do
  let (remaining, bindings) ← options.foldlM (init := (index, [])) fun (i, acc) (name, vars) ↦ do
    let n ← vars[i % vars.length]?
    return (i / vars.length, (name, n) :: acc)
  guard (remaining == 0)
  return bindings

/-- Single-line ASCII source spelling, including for binders whose names contain arbitrary bytes. -/
def spell (name : String) : String :=
  String.ofList (({ Spelling.profile with plain := isPlainAscii } : Spelling).spell name.toList)

/-- Prepare each byte range once. In each trial, compile the exact replacements reported to the
caller. When a parenthesized hole separates adjacent atoms its replacement needs whitespace. -/
def prepare (src : Compiler.Source) (doc : Doc) (sites : List Site) :
    List (String × String) → Option (ByteArray × List Lean.Json) := Id.run do
  let localSites := (sites.filterMap fun (h, path, span) ↦
    if path == src.path then some (h.name, span) else none).eraseDups
  if localSites.isEmpty then
    let bytes := Authoring.sourceBytes doc.eraseNotes
    return fun _ ↦ some (bytes, [])
  let bytes := Authoring.bytesOf src.text
  let starts := ((src.text.splitOn '\n').map (·.length + 1)).scanl (· + ·) 0 |>.toArray
  let offset (p : Locate.Pos) := starts[p.line - 1]?.getD 0 + p.col - 1
  let gap (i : Nat) (delimiter : Char) := bytes[i]?.any fun b ↦
    let c := Char.ofNat b.toNat
    c != delimiter && !Document.isSpace c
  let ranges := (localSites.mergeSort fun a b ↦ !Navigation.after a.2.start b.2.start).map
    fun (name, span) ↦ (name, span, offset span.start, offset span.stop + 1)
  return fun bindings ↦ do
    let mut edits := []
    let mut filled := ByteArray.empty
    let mut pos := 0
    for (name, span, start, stop) in ranges do
      let var ← bindings.lookup name
      let before := if start > 0 && gap (start - 1) '(' then " " else ""
      let after := if gap stop ')' then " " else ""
      let replacement := before ++ spell var ++ after
      filled := filled ++ bytes.extract pos start ++ replacement.toUTF8
      pos := stop
      edits := Json.object [("file", Lean.toJson src.path), ("span", Navigation.spanJson span),
        ("hole", Lean.toJson (spell name)), ("replacement", Lean.toJson replacement)] :: edits
    let d ← readDoc (Command.chars (filled ++ bytes.extract pos bytes.size))
    return (Authoring.sourceBytes d.eraseNotes, edits.reverse)

/-- Check bounded local-variable fillings and report source edits as one-based inclusive byte
ranges. The revision identifies the manifest, dependency manifests and sources read in this run. -/
def suggest (manifest : System.FilePath) (budget : Nat) : IO Lean.Json := do
  let paths := Manifest.documentPaths manifest (← Manifest.read manifest)
  let inputs ← paths.mapM fun path ↦ do return (path, ← IO.FS.readBinFile path)
  let read (path : System.FilePath) := do
    let some bytes := inputs.lookup path
      | throw <| IO.userError s!"{path}: manifest dependencies changed during search"
    return bytes
  let m ← Manifest.read manifest read
  Manifest.checkModules manifest m (readBytes := read)
  let sources ← (Manifest.sourcePaths manifest m).mapM fun path ↦ do
    let src : Compiler.Source := ⟨path.toString, Command.chars (← read path)⟩
    let d ← Authoring.readDocument path m.profile read
    return (src, d.doc)
  let notes ← sources.mapM fun (src, doc) ↦ do
    return (System.FilePath.mk src.path, ← IO.ofExcept (notesOf doc))
  let text := sources.foldl (init := ByteArray.empty) fun acc (_, doc) ↦
    (acc ++ Authoring.sourceBytes doc.eraseNotes).push 10
  let sites ← IO.ofExcept (Compiler.datatypeHoles manifest.toString (Command.chars text)
    (sources.map Prod.fst))
  let revision := toString (hash (inputs.map fun (p, b) ↦ (p.toString, b.data)))
  let report (status : String) (tried : Nat) (edits : List Lean.Json := []) :=
    Json.object [("status", Lean.toJson status), ("tried", Lean.toJson tried),
      ("revision", Lean.toJson revision), ("edits", Lean.toJson edits)]
  if sites.isEmpty then
    let b ← Authoring.compile manifest.toString (sources.map Prod.fst) text
    IO.ofExcept (m.checkEntries (Compiler.definedNames b))
    Authoring.checkExamples manifest m text none (some notes)
    return report "complete" 0
  let options := choices sites
  let parts := sources.map fun (s, d) ↦ prepare s d sites
  for i in [:budget] do
    let some bindings := assignment options i | return report "no-match" i
    let some trial := parts.mapM (· bindings) | continue
    let filled := trial.foldl (fun acc (part, _) ↦ (acc ++ part).push 10) ByteArray.empty
    let state := Layers.advance Layers.State.start filled
    let bundle := state.bind Layers.State.bundle <|> Compiler.checkedBundle (ofBytes filled)
    if let some b := bundle then
      IO.ofExcept (m.checkEntries (Compiler.definedNames b))
      if (← Authoring.firstFailedExample filled state notes).isNone then
        return report "found" (i + 1) (trial.flatMap Prod.snd)
  return report (if (assignment options budget).isSome then "budget" else "no-match") budget

end GebHost.Fillings
