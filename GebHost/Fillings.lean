/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebHost.Navigation

set_option doc.verso true

/-!
# Bounded search for fillings of datatype holes

The search chooses a visible variable or a declared datatype constructor with visible variables
for its fields. A named hole has one filling across its occurrences and instances. Each trial fills
all the holes together, compiles the program and checks its examples. The result describes
edits to the input revision. The search writes no source files.

## Main definitions

* {lit}`choices` — intersect the candidate terms at repeated occurrences.
* {lit}`suggest` — check up to the given number of complete assignments.

## Tags

datatype language, typed holes, bounded search, examples
-/

open Geb Geb.Kernel Geb.Kernel.Document

public section

namespace GebHost.Fillings

/-- A datatype hole with its location in the written program. -/
abbrev Site := DatatypeTyping.Hole × String × Locate.Span

/-- Single-line ASCII source spelling, including for binders whose names contain arbitrary bytes. -/
def spell (name : String) : String :=
  String.ofList (({ Spelling.profile with plain := isPlainAscii } : Spelling).spell name.toList)

/-- One head and the choices of local for each of its fields. The head includes any explicit
type arguments. Keeping the fields separate avoids constructing their Cartesian product. -/
structure Family where
  /-- The constructor or variable followed by its explicit type arguments, in source spelling. -/
  head : List String
  /-- Visible variable spellings for each field. -/
  fields : List (List String)

/-- Index a product in mixed radix, with its first coordinate varying fastest. -/
def coordinates {α : Type} (xs : List α) (size : α → Nat) (index : Nat) : Option (List Nat) := do
  let (rest, digits) ← xs.foldlM (init := (index, [])) fun (i, ds) x ↦ do
    let n := size x
    guard (n != 0)
    return (i / n, i % n :: ds)
  guard (rest == 0)
  return digits.reverse

/-- The number of fillings in a family. A nullary constructor has one. -/
def Family.size (f : Family) : Nat := (f.fields.map List.length).prod

/-- The filling at a position in the concatenated families of a hole. -/
def filling (fs : List Family) (index : Nat) : Option String := do
  let mut i := index
  for f in fs do
    if i < f.size then
      let ds ← coordinates f.fields List.length i
      let args ← (f.fields.zip ds).mapM fun (xs, d) ↦ xs[d]?
      match f.head ++ args with
      | [x] => return x
      | xs => return "(" ++ " ".intercalate xs ++ ")"
    i := i - f.size
  none

/-- Source scopes and the constructor names of each flat datatype instance in declaration order.
Both come from the module elaborator used by navigation. -/
structure Index where
  /-- The source scopes. -/
  scopes : Navigation.State := {}
  /-- Constructor names in marker order, indexed by the flat name of their datatype. -/
  datatypes : List (Ident × List Ident) := []

/-- Index the snapshot whose holes will be filled. -/
def indexSources (sources : List (Compiler.Source × Doc)) : Except String Index := do
  let inputs ← sources.mapM fun (src, doc) ↦ do
    let text := if (readBasic src.text).isSome then Command.chars (Authoring.sourceBytes doc)
      else src.text
    let forms ← (Locate.locate text).mapError (·.message)
    return ({ file := src.path, doc, forms } : Navigation.Source)
  let depth := 1 + (inputs.map fun src ↦ moduleCount (src.forms.map Navigation.erase)).sum
  let st ← inputs.foldlM (fun st src ↦ src.forms.foldlM (Navigation.walk depth src []) st) {}
  let forms := st.elaboration.out.flatMap fun f ↦
    if f.children.head?.any (isKw · "%generic") then f.children.drop 1 else [f]
  let ds := forms.filterMap fun f ↦ do
    guard (f.children.head?.any (isKw · "data"))
    return (← (← f.children[1]?).label,
      (f.children.drop 2).filterMap fun c ↦ c.children.head?.bind (·.label))
  return ⟨st, ds⟩

/-- Source spellings of a flat name in scope, shortest first. Template bodies are indexed
under their source prefix and checked under the prefix containing the reserved {lit}`%generic`. -/
def spellings (vis : Visible) (flatName : Ident) : List Ident :=
  let name := ("".intercalate ((String.ofList flatName).splitOn "%generic")).toList
  let names := vis.filterMap fun (n, fl) ↦ if fl == flatName || fl == name then some n else none
  names.mergeSort fun a b ↦ a.length ≤ b.length

/-- Print an explicit type argument at the source occurrence. An enclosing declaration's
type parameters denote its instance arguments. Nested datatype instances encode their uses
inside atoms, each nested name strictly shorter than the name enclosing it. -/
def typeArgument (vis : Visible) (aliases : List (Ident × Ident)) (arg : SExp) : Option String :=
  let step (unpack : SExp → Option String) := RoseTree.para fun a rs ↦ do
    let raw := RoseTree.node a (rs.map Prod.fst)
    let abbreviation := fun _ : Unit ↦
      (aliases.lookup (spellOf raw)).map fun n ↦ spell (String.ofList n)
    if let some n := a then
      if let some visible := (spellings vis n).head? then return spell (String.ofList visible)
      if ["T", "Unit", "List", "Prod", "Arrow"].contains (String.ofList n) then
        return String.ofList n
      if let some (head, args, []) := useOf? n then
        return ← (unpack (slist (atom head :: args))).orElse abbreviation
      return ← abbreviation ()
    return ← ((rs.mapM Prod.snd).map fun xs ↦ "(" ++ " ".intercalate xs ++ ")").orElse abbreviation
  Nat.rec (motive := fun _ ↦ SExp → Option String) (fun _ ↦ none) (fun _ ↦ step)
    ((spellOf arg).length + 1) arg

/-- Constructors of a hole's expected datatype. Field types, including a variadic field's
list type, come from the compiled typing's marker. -/
def constructors (index : Index) (site : Site) : List Family := Id.run do
  let (h, path, span) := site
  let some target := h.expected | return []
  unless target.label == 5 do return []
  let some dataName := target.children.head?.bind ofNameTree | return []
  let some names := index.datatypes.lookup dataName | return []
  let vis := (index.scopes.focusAt path span.start).available
  -- The compiled aliases include the source parameters standing for opaque sorts. Module
  -- elaboration qualifies a declaration parameter under the name of its instance.
  let subs := h.env.1.flatMap fun entry ↦ Id.run do
    let [n, ty] := entry.children | return []
    let some flatName := ofNameTree n | return []
    let source := match useOf? flatName with
      | some (owner, _, param@(_ :: _)) => qualify owner param
      | _ => flatName
    let raw := spellOf (Authoring.sexpOfTree (DatatypeTyping.typeForm ty))
    return (spellings vis source).map (raw, ·)
  let marker := GebBoot.«Typing.markerCtors» (GebBoot.«Typing.envMs» h.env)
    (DatatypeTyping.typeForm target)
  let globalAliases := index.scopes.elaboration.abbrs.flatMap fun (n, ty) ↦
    (spellings vis n).map (spellOf ty, ·)
  let args := ((useOf? dataName).map (·.2.1)).getD []
  let some args := args.mapM (typeArgument vis (subs ++ globalAliases)) | return []
  return (names.zip marker.2).flatMap fun (name, spec) ↦ Id.run do
    let [_, fixed, rest, tail] := spec.children | return []
    let head := ((useOf? name).map (·.1)).getD name
    -- A marker stores the expanded type form of each field. It can refer to a private
    -- datatype visible only through an alias at the hole.
    let matching (raw : Tree) (variadic : Bool) := h.locals.filterMap fun (n, ty) ↦ do
      let elem ← if variadic then DatatypeTyping.listElem ty else some ty
      guard (DatatypeTyping.same raw (DatatypeTyping.typeForm elem))
      return spell n
    let fields := fixed.children.map (matching · false)
    let fields := if rest.label == 0 then fields else fields ++ [matching tail true]
    return (spellings vis head).filterMap fun n ↦
      if h.locals.any (·.1.toList == n) then none else
        some ⟨spell (String.ofList n) :: args, fields⟩

/-- Intersect field choices before indexing any product. For constructor type arguments use
each source occurrence's first (unspecialized) obligation. Compiling the complete edit checks
all specializations of the same source. -/
def choices (index : Index) (sites : List Site) : List (String × List Family) :=
  (sites.map (·.1.name)).eraseDups.map fun name ↦ Id.run do
    let occurrences := sites.filter (·.1.name == name)
    let alternatives := (occurrences.eraseDupsBy (fun a b ↦ a.2 == b.2)).map fun site ↦
      let contexts := (occurrences.filter (·.2 == site.2)).map (·.1.candidates)
      let vars := (contexts.head?.getD []).filter fun n ↦ contexts.all (·.contains n)
      vars.map (fun n ↦ ⟨[spell n], []⟩) ++ constructors index site
    let common := (alternatives.head?.getD []).filterMap fun f ↦
      (alternatives.drop 1).foldlM (fun acc fs ↦ do
        let other ← fs.find? fun g ↦ g.head == acc.head && g.fields.length == acc.fields.length
        let fields := acc.fields.zipWith (fun xs ys ↦ xs.filter ys.contains) other.fields
        return { acc with fields }) f
    return (name, common)

/-- Index assignments across holes without materializing the product of their choices. -/
def assignment (options : List (String × List Family)) (index : Nat) :
    Option (List (String × String)) := do
  let ds ← coordinates options (fun (_, fs) ↦ (fs.map Family.size).sum) index
  (options.zip ds).mapM fun ((name, fs), i) ↦ do return (name, ← filling fs i)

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
      let term ← bindings.lookup name
      let before := if start > 0 && gap (start - 1) '(' then " " else ""
      let after := if gap stop ')' then " " else ""
      let replacement := before ++ term ++ after
      filled := filled ++ bytes.extract pos start ++ replacement.toUTF8
      pos := stop
      edits := Json.object [("file", Lean.toJson src.path), ("span", Navigation.spanJson span),
        ("hole", Lean.toJson (spell name)), ("replacement", Lean.toJson replacement)] :: edits
    let d ← readDoc (Command.chars (filled ++ bytes.extract pos bytes.size))
    return (Authoring.sourceBytes d.eraseNotes, edits.reverse)

/-- Check bounded fillings and report source edits as one-based inclusive byte ranges.
The revision identifies the manifest, dependency manifests and sources read in this run. -/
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
  let index ← if sites.any (fun s ↦ s.1.expected.any (·.label == 5)) then
      IO.ofExcept (indexSources sources) else pure {}
  let options := choices index sites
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
