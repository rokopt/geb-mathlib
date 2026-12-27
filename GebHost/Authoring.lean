/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import GebHost.Compiler
public import GebMirror.Authoring

set_option doc.verso true

/-!
# Proof-source execution and replay

The host reads a program's manifest and a proof document, compiles the program with the
bootstrap compiler, and runs the proof-source reader, prover and checker written in Geb.
Certificates carry their format, theory, profile and checked program. Replay compares that program
with the current compilation and checks the saved derivations against the source statements.
The host writes an output only after all checks succeed.

A proof document from version 2 names the documents whose theorems it cites, by forms
{lit}`(import PATH)`. The host resolves them, each against the directory of the document that
imports it, and gives the runner the development: the imported documents, each before those
importing it, and the document last. The runner reads the theorems of all of them as one list, so
the development's certificate holds the declarations of the imported theorems before the
document's own, and replays without the certificates of the imported documents.

A proof document from version 2 may name its program, by a form {lit}`(program NAME)`: the
manifest of that program name in the document's directory, or else in the nearest directory above
it that holds one. The host proves a document against the program it names where no manifest is
given, and a manifest given takes its place. Only the document proved is consulted: the documents
it imports are read against its program, so that a document holding in every program names none
and a development is proved again in a larger program by a document that imports it.

Where the runner rejects a development it reports its failures, each a reason and the theorem
concerned, which the host writes as a diagnostic at the theorem's name in the document that
states it ({name}`GebHost.Compiler.Diagnostic`). A theorem whose script leaves a hole open, or
does not prove it, is reported by its obligations instead: each hole, and each innermost step
that fails, at its place in the script as written, with the goal it is given. The goal is the
runner's statement of it, which the host prints in the authoring spelling; the host finds the
place by the positions of the script's children, after expanding the document's abbreviations as
the runner does. Nothing of this is checked: a development with an obligation has no
certificate, and the place and the goal are for the author.

A statement over the datatype language, {lit}`(typed …)` from version 7, has types and terms that
the compiler reads and the runner does not. The runner gives the definitions that hold the terms
of a development's such statements ({lit}`Authoring.typed`); the host compiles them after the
program's sources, and the development is read, proved and replayed against the program so
extended, which its certificate names. A statement the compiler rejects is a diagnostic at its
theorem's name.

A term names a definition of the program by its position, so a certificate and a cache are each
of one compiled program. The runner reads either of another program with the definitions it
names at their places in the present one, by the names the two programs give their definitions,
and what it reads is checked as any derivation is: a cache's items when a development is resumed
from it, and a certificate by {lit}`GebHost.Authoring.transport`, which writes the certificate of
the present program where that one replays.

## Main definitions

* {lit}`GebHost.Authoring.readDocument` reads authoring or strict durable documents.
* {lit}`GebHost.Authoring.checkExamples` checks the tree-valued examples in a program's notes.
* {lit}`GebHost.Authoring.development` reads a proof document after the documents it imports.
* {lit}`GebHost.Authoring.manifestOf` finds the manifest of the program a proof document names.
* {lit}`GebHost.Authoring.typedProgram` compiles, after a program, the definitions of a
  development's statements over the datatype language.
* {lit}`GebHost.Authoring.failuresOf`, {lit}`GebHost.Authoring.diagnosticsOf` read the failures
  the runner reports and locate their obligations.
* {lit}`GebHost.Authoring.execute` proves or replays a development.
* {lit}`GebHost.Authoring.transport` transports a certificate to the present program.
* {lit}`GebHost.Authoring.checkFile` checks a program's source or a proof document and writes
  nothing.

## Tags

authoring, proof script, certificate, document, command line
-/

open Geb Geb.Kernel Geb.Kernel.Document
open scoped FinEnum

@[expose] public section

namespace GebHost.Authoring

/-- A document from its authoring spelling or its strict durable encoding. -/
def readDocument (path : System.FilePath) (profile : Profile)
    (readBytes := IO.FS.readBinFile) : IO Durable := do
  IO.ofExcept profile.check
  let text := Command.chars (← readBytes path)
  if let some (header, doc) := readBasic text then
    let profile' ← IO.ofExcept (Profile.parse header)
    let d : Durable := ⟨profile', doc⟩
    unless decide (d.profile.toSExp = profile.toSExp) do
      throw <| IO.userError s!"{path}: document profile differs from the manifest"
    return d
  let some d := readDoc text
    | throw <| IO.userError s!"{path}: malformed source document"
  if d.items.any (headIs kwDoc) then
    throw <| IO.userError s!"{path}: malformed durable document"
  return ⟨profile, d⟩

/-- The inverse of the host's byte-to-character conversion. -/
def bytesOf (cs : List Char) : ByteArray :=
  ⟨(cs.map fun c ↦ c.toNat.toUInt8).toArray⟩

/-- The authoring spelling of a document, with every decoration retained. -/
def sourceBytes (d : Doc) : ByteArray :=
  bytesOf (printAt (defaultLayout .profile 100 d) d)

/-- Compile source with the current Geb compiler and retain its checked bundle; a rejection is
the diagnostics of what was compiled from the sources given
({name}`GebHost.Compiler.rendered`). -/
def compile (what : String) (sources : List Compiler.Source) (text : ByteArray) : IO Tree := do
  let input := ofBytes text
  let ranges ← Compiler.editorRangesRequested
  let b ← IO.ofExcept <| (Compiler.bundleResult input).mapError fun r ↦
    Compiler.rendered what sources r ranges
  unless (unbundle b).isSome do throw <| IO.userError "compiler returned a malformed bundle"
  return b

/-- The sources of a manifest in the authoring spelling, as written, in which a rejected program's
occurrences are found; a source in a strict encoding has no lines and columns to report. -/
def writtenSources (paths : List System.FilePath) : IO (List Compiler.Source) :=
  paths.filterMapM fun path ↦ do
    let s ← Compiler.Source.read path
    return if (readBasic s.text).isSome then none else some s

/-- The spans of examples in the order of the document's notes. A note is attached only
in a declaration block, so a quoted note or an opaque field contributes no occurrence. -/
def exampleSpans (items : List Locate.Located) : List Locate.Span :=
  let visit := RoseTree.para fun l (rs : List (Locate.Located × List Locate.Span)) ↦
    let t := RoseTree.node l (rs.map Prod.fst)
    if Locate.headIs kwNote t then
      (t.children.drop 1 |>.filter (Locate.headIs kwExample)).map (·.label.1)
    else if Locate.headIs kwModule t then (rs.drop 2).flatMap Prod.snd else []
  items.flatMap visit

/-- Locate a rejected example in an authoring source. Columns in an editor range count UTF-16
units, with an exclusive end. A strict encoding has no corresponding source range. -/
def exampleLocation (path : System.FilePath) (index : Nat) : IO String := do
  let bytes ← IO.FS.readBinFile path
  let text := Command.chars bytes
  if (readBasic text).isSome then return path.toString
  let .ok items := Locate.locate text | return path.toString
  let some sp := (exampleSpans items)[index]? | return path.toString
  return s!"{sp.editorLocation path.toString text}: error"

/-- Check the examples of the supplied documents against the supplied program text, returning
the source and index of the first failed example for the caller to locate. -/
def firstFailedExample (text : ByteArray) (state : Option Layers.State)
    (sources : List (System.FilePath × List (Document.Path × Note))) :
    IO (Option (System.FilePath × Nat × IO.Error)) := do
  let trace := (← IO.getEnv "GEB_LAYERS_TRACE").isSome
  for (path, notes) in sources do
    let mut index := 0
    for (name, fields) in notes do
      let declaration := ".".intercalate (name.map String.ofList)
      for field in fields do
        if let .example term value := field then
          let suffix := "\n(def __geb_example_actual (lam ((input T)) ".toList ++
            canonOf term ++ "))\n".toList ++
            "(def __geb_example_expected (lam ((input T)) ".toList ++
            canonOf value ++ "))\n".toList
          try
            let bytes := bytesOf suffix
            let kept := state.bind (Layers.advance · bytes) |>.bind Layers.State.bundle
            if trace then IO.eprintln s!"layers: example {declaration} reuse {kept.isSome}"
            let b ← match kept with
              | some b => pure b
              | none => compile path.toString [] (text ++ bytes)
            let some actual := runEntry b "__geb_example_actual".toList (leaf 0)
              | throw <| IO.userError s!"example of {declaration} does not return a tree"
            let some expected := runEntry b "__geb_example_expected".toList (leaf 0)
              | throw <| IO.userError s!"expected value of {declaration} \
                  does not return a tree"
            unless decide (actual = expected) do
              throw <| IO.userError s!"example of {declaration} \
                differs from its expected value"
          catch e =>
            return some (path, index, e)
          index := index + 1
  return none

/-- Check every note's example by compiling and evaluating its two tree-valued expressions. -/
def checkExamples (manifest : System.FilePath) (m : Manifest) (text : ByteArray)
    (state : Option Layers.State := none)
    (notes : Option (List (System.FilePath × List (Document.Path × Note))) := none) : IO Unit := do
  let sources ← match notes with
    | some ns => pure ns
    | none => (Manifest.sourcePaths manifest m).mapM fun p ↦ do
      return (p, ← IO.ofExcept (notesOf (← readDocument p m.profile).doc))
  if let some (path, index, e) ← firstFailedExample text state sources then
    throw <| IO.userError s!"{← exampleLocation path index}: {e}"

/-- A manifest's compiled program and the text from which its examples are checked; with a
directory of kept states, the program is compiled a layer at a time
({name}`GebHost.Layers.compile`), and the state after its layers is given with it. Each requested
example extends the same final state with its two expressions. If the layers require
whole-program compilation, the example uses it too. -/
def readProgram (path : System.FilePath) (cache : Option System.FilePath := none)
    (examples := false) :
    IO (Manifest × ByteArray × Tree × Option Layers.State) := do
  let m ← Manifest.readProgram path
  let paths := Manifest.sourcePaths path m
  let mut layers := #[]
  let mut notes := #[]
  for layer in Compiler.layerPaths path m do
    let mut bytes := ByteArray.empty
    for src in layer do
      let d ← readDocument src m.profile
      let fields ← IO.ofExcept (notesOf d.doc)
      if examples && !fields.isEmpty then notes := notes.push (src, fields)
      bytes := (bytes ++ sourceBytes d.doc.eraseNotes).push 10
    layers := layers.push bytes
  let text := layers.foldl (· ++ ·) ByteArray.empty
  let state ← match cache with
    | some dir => Layers.compile dir layers.toList
    | none => pure none
  let b ← match state.bind Layers.State.bundle with
    | some b => pure b
    | none => compile path.toString (← writtenSources paths) text
  let some ds := unbundle b | throw <| IO.userError "malformed bundle"
  IO.ofExcept (m.checkEntries (ds.map fun d ↦ String.ofList d.1))
  if examples then checkExamples path m text state (some notes.toList)
  return (m, text, b, state)

/-! ## Developments -/

/-- The head of a proof document, {lit}`proofs`. -/
def kwProofs : List Char := "proofs".toList

/-- The head of an import, {lit}`import`. -/
def kwImport : List Char := "import".toList

/-- The head of a theorem, {lit}`theorem`. -/
def kwTheorem : List Char := "theorem".toList

/-- The head of a definition that a development declares, {lit}`definition`. -/
def kwDefinition : List Char := "definition".toList

/-- The head of the form naming a document's program, {lit}`program`. -/
def kwProgram : List Char := "program".toList

/-- Whether an atom names a supported proof profile at or above the given version. -/
def proofVersionFrom (first : ℕ) (atom : Option (List Char)) : Bool :=
  (List.range' first (14 - first)).any fun v ↦ atom == some (toString v).toList

/-- The atoms of the forms {lit}`(HEAD ATOM)` of a given head among those of a proof document's
form {lit}`(proofs V …)`, or what rejects them: such a form in a document of a version before 2,
which reads none. -/
def headerAtoms (head : List Char) (d : Doc) : Except String (List String) :=
  match d.items.find? (headIs kwProofs) with
  | some root =>
    let atoms := root.children.filterMap fun c ↦
      match c.children with
      | [_, p] => if headIs head c && p.children.isEmpty then p.label.2.map String.ofList else none
      | _ => none
    let version := root.children[1]?.bind (·.label.2)
    if atoms.isEmpty || proofVersionFrom 2 version then .ok atoms
    else .error s!"a document of a version before 2 has no form ({String.ofList head} …)"
  | none => .ok []

/-- The paths a proof document imports: the atoms of its forms {lit}`(import PATH)`. -/
def importsOf (d : Doc) : Except String (List String) := headerAtoms kwImport d

/-- The name of the program a proof document names, by its form {lit}`(program NAME)`, where it
names one; a document names no more than one. -/
def programOf (d : Doc) : Except String (Option String) :=
  (headerAtoms kwProgram d).bind fun names ↦
    match names with
    | [] => .ok none
    | [name] => .ok (some name)
    | _ => .error "the document names more than one program"

/-- The greatest number of documents of a development. -/
def documentLimit : Nat := 4096

/-- The documents of a development: those a proof document imports, and those they import, each
before the documents importing it, and the document last. An import is a path as a manifest's
source is ({name}`Geb.Kernel.Manifest.validSource`), resolved against the importing document's
directory, and a document is read once however many import it. An import that does not read is
reported with the document importing it, and imports that return to a document are rejected. -/
def development (proofs : System.FilePath) (profile : Profile) :
    IO (List (System.FilePath × Durable)) := do
  let mut seen : List (String × Durable × List String) := []
  let mut work : List (String × Option String) := [(proofs.toString, none)]
  for _ in [0:documentLimit] do
    match work with
    | [] => break
    | (p, importer) :: rest =>
      work := rest
      if seen.any (·.1 == p) then continue
      let d ← match importer with
        | none => readDocument p profile
        | some i =>
          try readDocument p profile
          catch e => throw <| IO.userError s!"{i}: the import {p} does not read: {e}"
      let imports ← (← IO.ofExcept ((importsOf d.doc).mapError (s!"{p}: {·}"))).mapM fun s ↦ do
        unless Manifest.validSource s do
          throw <| IO.userError s!"{p}: the import {s} is not a relative path below the document"
        return (Manifest.resolve p s).toString
      seen := seen ++ [(p, d, imports)]
      work := imports.map (·, some p) ++ work
  unless work.isEmpty do
    throw <| IO.userError s!"{proofs}: the development has more than {documentLimit} documents"
  let mut ordered : List (System.FilePath × Durable) := []
  for _ in seen do
    for (p, d, imports) in seen do
      if !ordered.any (·.1.toString == p) &&
          imports.all (fun i ↦ ordered.any (·.1.toString == i)) then
        ordered := ordered ++ [(System.FilePath.mk p, d)]
  unless ordered.length == seen.length do
    throw <| IO.userError s!"{proofs}: the imports of the development return to a document"
  return ordered

/-- An S-expression as the Geb reader holds it: an atom the node of label 1 over the leaves of
its characters, a list the node of label 2 over its elements ({lit}`sexpOfTree` inverts it). -/
def treeOfSExp : SExp → Tree :=
  RoseTree.elim fun a rs ↦
    match a with
    | some s => mk 1 (s.map fun c ↦ leaf c.toNat)
    | none => mk 2 rs

/-- The sources of a development as the runner written in Geb reads them: the node of its
documents, each the node of its characters in the authoring spelling, followed, where the
program writes instances of modules with parameters ({name}`Geb.Kernel.instancesOf`), by the
node of label 1 over them. -/
def sourcesTree (docs : List (System.FilePath × Durable)) (instances : List SExp := []) : Tree :=
  mk 0 (docs.map (fun d ↦ ofBytes (sourceBytes d.2.doc)) ++
    if instances.isEmpty then [] else [mk 1 (instances.map treeOfSExp)])

/-- The instances of modules with parameters a program's text writes
({name}`Geb.Kernel.instancesOf`). -/
def instancesIn (text : ByteArray) : List SExp :=
  Geb.Kernel.instancesOf ((readSExps (text.data.toList.map fun b ↦ Char.ofNat b.toNat)).getD [])

/-- The certificate format of a development's version, that of its last document: version 0
saves one declaration for each theorem, and the later versions save each theorem followed by its
companion, version 2 the theorems of the documents imported before its own, version 3 the
connectives' rules before every theorem, and version 4 the rules of every connective and, after
them, the declarations of the definitions the development declares. Version 5 preserves formula
conclusions in their declarations and gives them companions equating them with truth, and
versions 6 through 9 save what version 5 does. Version 10 inserts the arithmetic prefix and its
readiness declaration before the declarations of the source, and versions 11 through 13 save the
same declarations. -/
def formatOf (version : Tree) : Tree :=
  nameTree (match version.label with
    | 0 => "geb-proof/v1"
    | 1 => "geb-proof/v2"
    | 2 => "geb-proof/v3"
    | 3 => "geb-proof/v4"
    | 4 => "geb-proof/v5"
    | 5 => "geb-proof/v6"
    | 6 => "geb-proof/v7"
    | 7 => "geb-proof/v8"
    | 8 => "geb-proof/v9"
    | 9 => "geb-proof/v10"
    | 10 => "geb-proof/v11"
    | 11 => "geb-proof/v12"
    | 12 => "geb-proof/v13"
    | _ => "geb-proof/v14").toList

/-! ## Failures and obligations -/

/-- An obligation the runner reports of a theorem's script ({lit}`Authoring.reportOf` of
{lit}`bootstrap/authoring.geb`): a hole the script leaves open, or a step of the script that
does not prove the goal it is given. -/
structure Obligation where
  /-- Whether the obligation is a hole's, and not a failing step's. -/
  hole : Bool
  /-- Whether a failed reduction reached its fuel boundary. -/
  exhausted : Bool
  /-- The name of the hole. -/
  name : String
  /-- The positions of the children from the script down to the hole or the step. -/
  path : List Nat
  /-- The goal, a statement of the internal language as the Geb reader reads one. -/
  goal : Tree

/-- A failure the runner reports of a development: its reason, the theorem it concerns, where it
concerns one, and the obligations of that theorem's script. -/
structure Failure where
  /-- The number of the reason. -/
  why : Nat
  /-- The name of the theorem. -/
  name : Option String
  /-- The obligations. -/
  obligations : List Obligation

/-- The obligation a tree reports: the node of its kind over the hole's name, the node of its path
and its goal. -/
def obligationOf (t : Tree) : Option Obligation :=
  match t.children with
  | [name, path, goal] =>
    some ⟨t.label == 0, t.label == 2, String.ofList ((ofNameTree name).getD []),
      path.children.map (·.label),
      goal⟩
  | _ => none

/-- The failures a runner's report holds: each the node of its reason, the name of the theorem it
concerns, empty where it concerns none, and the theorem's obligations. -/
def failuresOf (report : Tree) : List Failure :=
  report.children.map fun f ↦
    match f.children with
    | why :: name :: obs =>
      ⟨why.label, (ofNameTree name).bind fun cs ↦
        if cs.isEmpty then none else some (String.ofList cs), obs.filterMap obligationOf⟩
    | _ => ⟨0, none, []⟩

/-- The message of a reason and the theorem it concerns. -/
def reasonMessage (why : Nat) (name : String) : String :=
  match why with
  | 1 => s!"the name {name} is declared before, by a theorem or a definition"
  | 2 => s!"the theorem {name} is not (theorem NAME STATEMENT (by SCRIPT)), or its statement \
    does not read"
  | 3 => s!"the script of the theorem {name} does not read"
  | 4 => s!"the script of the theorem {name} does not prove it"
  | 5 => s!"the sides of the theorem {name} have no weak normal forms within the budget"
  | 6 => "the derivations of the development do not check"
  | 7 => s!"the script of the theorem {name} leaves holes open"
  | 8 => s!"the definition {name} is not (definition NAME ((x TYPE) …) TYPE TERM) of a name \
    that a variable may take and no definition of the program has, or its term does not read \
    or does not check"
  | _ => "a document of the development is not (proofs V FORM…) of a version this host reads \
    with a theorem, or a document of version 0 is combined with others, or a document imports \
    one of a later version"

/-- The S-expression a tree of the Geb reader holds: an atom is the node of label 1 over the
leaves of its characters, and a list the node of label 2 over its elements. -/
def sexpOfTree : Tree → SExp :=
  RoseTree.para fun l rs ↦
    if l == 1 then atomOf (rs.map fun r ↦ Char.ofNat r.1.label) else listOf (rs.map Prod.snd)

/-- The greatest length of a goal written on the line of its diagnostic alone. -/
def goalWidth : Nat := 72

/-- A goal as a diagnostic's message holds it: on the diagnostic's line, so that an editor
reading diagnostics a line at a time keeps it, and, where it is longer than
{name}`goalWidth`, also laid out on the lines after, each indented. -/
def goalText (goal : Tree) : String :=
  let d : Doc := ⟨[plain (sexpOfTree goal)], []⟩
  let printed (ds : Array (Bool × ℕ)) : List Char :=
    ((printAt ds d).reverse.dropWhile (· == '\n')).reverse
  let line := printed #[]
  if line.length ≤ goalWidth then String.ofList line
  else
    String.ofList (line ++ '\n' :: ' ' :: ' ' ::
      (printed (defaultLayout .profile 98 d)).flatMap fun c ↦
        if c == '\n' then ['\n', ' ', ' '] else [c])

/-- The message of an obligation of a theorem's script. -/
def obligationMessage (name : String) (o : Obligation) : String :=
  (if o.hole then s!"the script of the theorem {name} leaves the hole ?{o.name} open, at the goal "
    else if o.exhausted then s!"the script of the theorem {name} does not prove it: \
      this step exhausted its reduction budget, at the goal "
    else s!"the script of the theorem {name} does not prove it: this step does not prove the \
      goal ") ++ goalText o.goal

/-- The head of an abbreviation, {lit}`abbreviation`. -/
def kwAbbreviation : List Char := "abbreviation".toList

/-- A located S-expression with every span replaced by one. -/
def relocate (sp : Locate.Span) (t : Locate.Located) : Locate.Located :=
  t.map fun l ↦ (sp, l.2)

/-- The items a located S-expression stands for under abbreviations, the latest first, as
{lit}`Authoring.expandItems` expands them: an atom naming an abbreviation is its items, each at
the atom's span, since the text holds them there. -/
def expandItems (table : List (List Char × List Locate.Located)) :
    Locate.Located → List Locate.Located :=
  RoseTree.elim fun l rs ↦
    match l.2.bind fun name ↦ table.find? (·.1 == name) with
    | some (_, items) => items.map (relocate l.1)
    | none => [RoseTree.node l rs.flatten]

/-- The forms of a proof document's form {lit}`(proofs V …)` as the runner reads them
({lit}`Authoring.readDocument`), each located: from version 2 without the forms the host
resolves, and in version 3 with the abbreviations expanded and left out. -/
def formsOf (root : Locate.Located) : List Locate.Located :=
  let v := ((root.children[1]?.bind (·.label.2)).bind decimal?).getD 0
  let fs := (root.children.drop 2).filter fun f ↦
    !(v > 1 && f.children.length == 2 && (Locate.headIs kwImport f || Locate.headIs kwProgram f))
  (fs.foldl (fun (st : List (List Char × List Locate.Located) × List Locate.Located) f ↦
    match f.children with
    | _ :: n :: item :: items =>
      match n.label.2 with
      | some name =>
        if v > 2 && Locate.headIs kwAbbreviation f && n.children.isEmpty && !name.isEmpty &&
            !isNumeral name then
          ((name, (item :: items).flatMap (expandItems st.1)) :: st.1, st.2)
        else (st.1, st.2 ++ expandItems st.1 f)
      | none => (st.1, st.2 ++ expandItems st.1 f)
    | _ => (st.1, st.2 ++ expandItems st.1 f)) ([], [])).2

/-- The form of a theorem, or of a definition, in a document as written, as the runner reads
it: the last form of that name among the forms of its form {lit}`(proofs V …)`. -/
def theoremForm (text : List Char) (name : String) : Option Locate.Located :=
  match Locate.locate text with
  | .ok items =>
    ((items.filter (Locate.headIs kwProofs)).flatMap formsOf).reverse.find? fun t ↦
      (Locate.headIs kwTheorem t || Locate.headIs kwDefinition t) &&
        (t.children[1]?.bind (·.label.2)) == some name.toList
  | .error _ => none

/-- The script of a theorem's form at a path: the script of its form {lit}`(by SCRIPT)`, and at
each position of the path the child of that position. -/
def scriptAt (t : Locate.Located) (path : List Nat) : Option Locate.Located :=
  path.foldl (fun node i ↦ node.bind (·.children[i]?))
    (t.children[3]?.bind (·.children[1]?))

/-- The diagnostics of a failure the runner reports: of each obligation at the hole or the step
of the script it concerns, in the last document as written that states the theorem, and of a
failure without obligations at the theorem's name; where no document as written states the
theorem, at the proof document without a position. -/
def diagnosticsOf (proofs : String) (written : List Compiler.Source) (f : Failure) :
    List Compiler.Diagnostic :=
  let name := f.name.getD ""
  let stated := f.name.bind fun n ↦ written.reverse.findSome? fun s ↦
    (theoremForm s.text n).map (s.path, ·)
  let report (sp : Option Locate.Span) (message : String) : Compiler.Diagnostic :=
    match stated with
    | some (path, t) => ⟨path, some (sp.getD (Compiler.nameSpan t)), message⟩
    | none => ⟨proofs, none, message⟩
  if f.obligations.isEmpty then [report none (reasonMessage f.why name)]
  else f.obligations.map fun o ↦
    report (stated.bind fun st ↦ (scriptAt st.2 o.path).map (·.label.1)) (obligationMessage name o)

/-- The diagnostics of a development the runner written in Geb rejects, one to a line but for the
lines of a goal laid out. -/
def rejection (proofs : String) (written : List Compiler.Source) (report : Tree) : String :=
  "\n".intercalate (((failuresOf report).flatMap (diagnosticsOf proofs written)).map (·.render))

/-- A present tree's content, or the diagnostics of the failures the runner reports in its
place; the empty tree is the runner's rejection of the program. -/
def present (proofs : String) (written : List Compiler.Source) (result : Tree) :
    Except String Tree :=
  if result.label == 1 then .ok (GebMirror.Metalogic.«Prelude.get» result)
  else if result.label == 2 then .error (rejection proofs written result)
  else .error s!"{proofs}: the program has no translation into the metalogic"

/-- The theory of the proofs a certificate or a cache keeps: the internal language's derivations
with the steps of conversion, each naming a reduction that the check computes. -/
def theoryName : Tree := nameTree "free-topos/conversion/v1".toList

/-- The theory of the derivations of the internal language's rules alone, which a certificate or
a cache written before the steps of conversion names. Such a derivation is a proof of the theory
with those steps in which none occurs. -/
def baseTheoryName : Tree := nameTree "free-topos/base/v1".toList

/-- Whether a certificate or a cache names a theory whose proofs the check of certificates reads:
the theory written, or that of the derivations without steps. -/
def readsTheory (theory : Tree) : Bool :=
  decide (theory = theoryName) || decide (theory = baseTheoryName)

/-- The certificate format and theory are separate from the kernel image's wire version. -/
def envelope (format : Tree) (profile : Profile) (program certificate : Tree) : Tree :=
  mk 0 [format, theoryName, nameTree (canonOf profile.toSExp), program, certificate]

/-- The compiled program a certificate was produced against and the development it saves, read
only for the format, theory and profile against which it was produced. -/
def savedOf (expected : Tree) (profile : Profile) (saved : Tree) : Except String (Tree × Tree) :=
  match saved.children with
  | [format, theory, header, source, cert] =>
    if saved.label == 0 && decide (format = expected) && readsTheory theory &&
        decide (header = nameTree (canonOf profile.toSExp)) then
      .ok (source, cert)
    else .error "certificate format, theory, profile, or compiled program differs"
  | _ => .error "malformed certificate envelope"

/-- Read a certificate only for the format, program and theory against which it was produced. -/
def certificateOf (expected : Tree) (profile : Profile) (program : Tree) (saved : Tree) :
    Except String Tree := do
  let (source, cert) ← savedOf expected profile saved
  unless decide (source = program) do
    throw "certificate format, theory, profile, or compiled program differs"
  return cert

/-! ## The program a document names -/

/-- A proof document as written, read without the profile of its program: its strict encoding
carries its own, and its authoring spelling needs none. -/
def proofDocument (path : System.FilePath) : IO Doc := do
  let text := Command.chars (← IO.FS.readBinFile path)
  if let some (_, doc) := readBasic text then return doc
  let some d := readDoc text | throw <| IO.userError s!"{path}: malformed source document"
  return d

/-- The manifest of the program of a name, for a proof document: the manifest of that program
name in the document's directory, or else in the nearest directory above it that holds one. A
directory holding several is rejected. -/
def manifestNamed (proofs : System.FilePath) (name : String) : IO System.FilePath := do
  let target ← IO.FS.realPath proofs
  for d in (Compiler.ancestors target.toString).drop 1 do
    let found ← (← Compiler.manifestsIn d).filterM fun path ↦ do
      return match ← (Manifest.read path).toBaseIO with
        | .ok m => m.name == name
        | .error _ => false
    match found with
    | [path] => return path
    | [] => continue
    | _ => throw <| IO.userError s!"{proofs}: several manifests of {d} name the program {name}"
  throw <| IO.userError
    s!"{proofs}: no manifest of the program {name} is in the document's directory or above it"

/-- The manifest a proof document is proved against where none is given: that of the program it
names. -/
def manifestOf (proofs : System.FilePath) : IO System.FilePath := do
  let d ← proofDocument proofs
  match ← IO.ofExcept ((programOf d).mapError (s!"{proofs}: {·}")) with
  | some name => manifestNamed proofs name
  | none => throw <| IO.userError s!"{proofs}: the document names no program; give its manifest"

/-! ## Proving and replaying -/

/-! ## Statements over the datatype language -/

/-- The prefix of the name of the definition that holds the terms of a theorem's statement over
the datatype language, before the theorem's name ({lit}`Authoring.typedPrefix` of
{lit}`bootstrap/authoring.geb`). -/
def typedPrefix : String := "__geb_statement_"

/-- The name of the declaration a subject of a rejection concerns, where it concerns one. -/
def subjectName : Compiler.Subject → Option String
  | .declaration n _ | .term n _ | .expanded n _ | .hole n _ => some n
  | _ => none

/-- The diagnostic of the compiler's rejection of the definitions of a development's statements
over the datatype language: where the rejection concerns the definition of a theorem's statement,
at the theorem's name in the last document as written that states it, and otherwise at the proof
document without a position. -/
def typedRejection (proofs : String) (written : List Compiler.Source) (r : Compiler.Rejection) :
    Compiler.Diagnostic :=
  -- Prefixes are compared as lists of characters: the comparisons of strings depend on choice.
  let after (pre text : String) : Option String :=
    if pre.toList.isPrefixOf text.toList then
      some (String.ofList (text.toList.drop pre.toList.length))
    else none
  match (subjectName r.subject).bind (after typedPrefix) with
  | some name =>
    -- The compiler's message names the definition; the diagnostic names the theorem.
    let detail := (after s!"{typedPrefix}{name} does not check" r.message).getD s!": {r.message}"
    let message :=
      s!"the statement of the theorem {name} does not check in the datatype language{detail}"
    match written.reverse.findSome? fun s ↦ (theoremForm s.text name).map (s.path, ·) with
    | some (path, t) => ⟨path, some (Compiler.nameSpan t), message⟩
    | none => ⟨proofs, none, message⟩
  | none =>
    ⟨proofs, none, s!"the statements over the datatype language do not compile: {r.message}"⟩

/-- A program's forms with forms added at the end of the module of a path from the root, the
module itself found by its path as the elaboration qualifies it ({name}`Geb.Kernel.qualify`).
Each list is elaborated under the path of the module it lies in, which a form
{lit}`(module NAME …)` extends by its name for the forms in it. -/
def appendInModule (path : List Char) (extra : List SExp) (forms : List SExp) : List SExp :=
  let under : SExp → List Char → SExp := RoseTree.elim fun a rs pre ↦
    match a with
    | some s => atom s
    | none =>
      let kids := rs.map (· pre)
      match kids with
      | k :: n :: _ =>
        match k.label, n.label with
        | some kw, some name =>
          if kw == "module".toList then
            let inner := Geb.Kernel.qualify pre name
            let kids := rs.map (· inner)
            slist (if inner == path then kids ++ extra else kids)
          else slist kids
        | _, _ => slist kids
      | _ => slist kids
  forms.map (under · [])

/-- The program a development is read against: a manifest's program, and after it the
definitions that hold the terms of the development's statements over the datatype language
({lit}`Authoring.typed`), which the compiler types and erases with the program, writing the
instances of the declarations with type parameters and the recognizers they refer to. The
definitions extend the state after the program's layers where one is kept, as an example's
expressions do, and are otherwise compiled with the program's text. The definitions of the
statements of theorems about a module are added at the end of the module
({name}`appendInModule`), so that every instance of it holds them under its own name, and the
program is then compiled whole. A development with no such statement is read against the
manifest's program as it is. -/
def typedProgram (proofs : String) (written : List Compiler.Source) (text : ByteArray)
    (state : Option Layers.State) (b input : Tree) : IO Tree := do
  let out := GebMirror.Metalogic.«Authoring.typed» input
  let (forms, groups) := match out.label, out.children with
    | 1, [root, gs] => (root.children, gs.children.map sexpOfTree)
    | _, _ => (out.children, [])
  if forms.isEmpty && groups.isEmpty then return b
  let suffix := bytesOf (forms.flatMap fun f ↦ canonOf (sexpOfTree f) ++ ['\n'])
  if groups.isEmpty then
    if let some b' := state.bind (Layers.advance · suffix) |>.bind Layers.State.bundle then
      return b'
  let text ← if groups.isEmpty then pure text else do
    let some sx := readSExps (text.data.toList.map fun b ↦ Char.ofNat b.toNat)
      | throw <| IO.userError "the program does not read"
    let sx ← groups.foldlM (fun acc g ↦ do
      let (some path, defs) := (g.children.head?.bind (·.label), g.children.drop 1) | pure acc
      let out := appendInModule path defs acc
      if !defs.isEmpty && decide (out = acc) then
        throw <| IO.userError
          s!"{proofs}: the program declares no module {String.ofList path}"
      pure out) sx
    pure (bytesOf (sx.flatMap fun f ↦ canonOf f ++ ['\n']))
  let file := ofBytes (text ++ suffix)
  let b' ← IO.ofExcept <| (Compiler.bundleResult file).mapError fun r ↦
    (typedRejection proofs written r).render
  unless (unbundle b').isSome do throw <| IO.userError "compiler returned a malformed bundle"
  return b'

/-- A development read against its program: the profile, the compiled program, the development's
sources as the runner reads them, its documents as written, and its certificate's format. The
compiled program is the manifest's followed by the definitions of the development's statements
over the datatype language ({name}`typedProgram`). -/
structure Session where
  /-- The profile of the program's manifest. -/
  profile : Profile
  /-- The compiled program. -/
  program : Tree
  /-- The sources of the development. -/
  input : Tree
  /-- The documents of the development in the authoring spelling, as written. -/
  written : List Compiler.Source
  /-- The format of the development's certificate. -/
  format : Tree

/-- Read a development, its documents already read and as written, against a compiled program
and the text it was compiled from, with the state after its layers where one is kept; a
development whose documents do not read is the diagnostic of what rejects them, and its statements
are read by the run it is read for. -/
def Session.ofProgram (profile : Profile) (proofs : String)
    (docs : List (System.FilePath × Durable)) (written : List Compiler.Source) (text : ByteArray)
    (state : Option Layers.State) (b : Tree) : IO Session := do
  let input := sourcesTree docs (instancesIn text)
  let b ← typedProgram proofs written text state b input
  let version ← IO.ofExcept
    (present proofs written (GebMirror.Metalogic.«Authoring.version» b input))
  return ⟨profile, b, input, written, formatOf version⟩

/-- Read a development against a manifest's program, whose examples are checked; a development
that does not read is the diagnostic of what rejects it. -/
def Session.read (manifest proofs : String) (cache : Option System.FilePath := none) :
    IO Session := do
  let (m, text, b, state) ← readProgram manifest cache (examples := true)
  let docs ← development proofs m.profile
  Session.ofProgram m.profile proofs docs (← writtenSources (docs.map (·.1))) text state b

/-! ## The cache of a development -/

/-- How the declarations of a development's theorems were come by in a run resumed from a cache:
the numbers of theorems whose declarations were taken from the cache as they stand, whose
cached derivations were checked again, whose scripts were run and proved them, and that are
not proved. -/
structure Uses where
  /-- Taken from the cache as they stand. -/
  taken : Nat
  /-- The cache's derivation, checked with the present entries. -/
  checked : Nat
  /-- Proved by its script. -/
  proved : Nat
  /-- Not proved. -/
  unproved : Nat

/-- The uses a runner reports: a node of one number for each theorem, 0 by its script, 1 by a
check of the cache's derivation, 2 taken from the cache and 3 not proved. -/
def usesOf (t : Tree) : Uses :=
  let count (k : Nat) := (t.children.filter (·.label == k)).length
  ⟨count 2, count 1, count 0, count 3⟩

/-- A line of the uses of a cache. -/
def Uses.render (u : Uses) : String :=
  s!"cache: {u.taken} taken, {u.checked} checked, {u.proved} proved, {u.unproved} not proved"

/-- The format of a development's cache, separate from that of its certificate. -/
def cacheFormat : Tree := nameTree "geb-proof-cache/v2".toList

/-- The file of a proof document's cache in a directory of caches: the document's file name
before a number of its path, so that documents of one name in several directories have
several caches. The number identifies nothing: a cache is read for the items it holds, each
of a theorem's name, statement and script, whichever document left it. -/
def cachePath (dir : System.FilePath) (proofs : System.FilePath) : IO System.FilePath := do
  let real ← IO.FS.realPath proofs
  let name := String.ofList (real.toString.toList.reverse.takeWhile (· != '/')).reverse
  return ⟨s!"{dir}/{name}.{(hash real.toString).toNat}.cache"⟩

/-- The cache a file holds for a development, and the compiled program it is of: the cache of a
file that is absent, does not read, or is of another format, theory or profile is empty, and of
no program. -/
def readCache (path : System.FilePath) (profile : Profile) : IO (Tree × Tree) := do
  unless ← path.pathExists do return (leaf 0, leaf 0)
  let some saved := readImageShared (← IO.FS.readBinFile path) | return (leaf 0, leaf 0)
  match saved.children with
  | [format, theory, header, source, cache] =>
    if saved.label == 0 && decide (format = cacheFormat) && readsTheory theory &&
        decide (header = nameTree (canonOf profile.toSExp)) then
      return (cache, source)
    else return (leaf 0, leaf 0)
  | _ => return (leaf 0, leaf 0)

/-- Write a development's cache, a file of a directory of caches, beside the format, theory,
profile and compiled program it is of, through a file renamed into its place, so that a run
interrupted leaves the cache whole. -/
def writeCache (dir path : System.FilePath) (profile : Profile) (program cache : Tree) :
    IO Unit := do
  IO.FS.createDirAll dir
  -- The saved-file check and Prove Statements can write the same development concurrently.
  let tmp : System.FilePath := ⟨s!"{path}.{← IO.Process.getPID}.tmp"⟩
  IO.FS.writeBinFile tmp (writeImageStreamed (mk 0 [cacheFormat, theoryName,
    nameTree (canonOf profile.toSExp), program, cache]))
  IO.FS.rename tmp path

/-- The resumption that holds the equal subtrees of the items it moves once is the resumption. -/
theorem resumeSharing_sharing :
    GebMirror.Metalogic.«Authoring.resumeSharing» Packed.sharing =
      GebMirror.Metalogic.«Authoring.resume» := by
  rw [show Packed.sharing = fun t ↦ t from funext Packed.sharing_eq]
  rfl

/-- The certificate the runner finds for a development, or the diagnostics of its failures. With
a directory of caches the development is resumed from the cache of its proof document there
({lit}`Authoring.resume`), which the runner is given with the compiled program it is of: the
items of a cache of another program are read with the definitions they name at their places in
this one, by the definitions' names, and their derivations are taken when their transitive
definition dependencies agree, or checked otherwise. Where the development
reads, the cache is then written as the run leaves it, whether or not the development is proved,
beside the compiled program its items were checked with, and a line of how the theorems'
declarations were come by is printed, which names no file, so that an editor reading diagnostics
of the form {lit}`FILE: MESSAGE` reads none in it. Where {lit}`unchecked` holds, the derivations
of an item with unchanged dependencies are taken at any position without a check, so that the
certificate, and the cache written, hold derivations that only a replay checks. -/
def Session.run (s : Session) (proofs : String) (caches : Option System.FilePath)
    (unchecked : Bool := false) : IO Tree := do
  match caches with
  | none =>
    IO.ofExcept
      (present proofs s.written (GebMirror.Metalogic.«Authoring.prove» s.program s.input))
  | some dir =>
    let path ← cachePath dir proofs
    let (cache, old) ← readCache path s.profile
    let out := GebMirror.Metalogic.«Authoring.resumeSharing» Packed.sharing s.program s.input
      cache old (leaf (if unchecked then 1 else 0))
    match out.children with
    | [result, cache', uses] =>
      -- A development that does not read reports no theorem, and its cache is left as it is.
      unless uses.children.isEmpty do
        unless decide (old = s.program) && decide (cache' = cache) do
          writeCache dir path s.profile s.program cache'
        IO.println (usesOf uses).render
      IO.ofExcept (present proofs s.written result)
    | _ => throw <| IO.userError s!"{proofs}: the runner returned no development"

/-- The certificate the runner finds for a development ({name}`Session.run`), which, where it
is to be verified, replays; a theorem its script does not prove is the diagnostic of its
obligations. -/
def Session.prove (s : Session) (proofs : String) (caches : Option System.FilePath := none)
    (verify : Bool := true) (unchecked : Bool := false) : IO Tree := do
  let cert ← s.run proofs caches unchecked
  if verify then
    unless (GebMirror.Metalogic.«Authoring.replay» s.program s.input cert).label == 1 do
      throw <| IO.userError s!"{proofs}: generated certificate does not replay"
  return cert

/-- Prove or replay a development, reporting rejection without replacing an existing output. The
development is the proof document after the documents it imports. A failure the runner reports
of a theorem is a diagnostic at the theorem's name. A development proved with a directory of
caches is resumed from its cache there, and its certificate replays before it is written, as
that of any development proved, save that a stage, a development proved to leave its cache for
a development that imports it, takes the derivations of the cache's items with unchanged
dependencies unchecked and does not replay: its certificate proves nothing until it replays, and
the development that imports it is replayed in full. -/
def execute (mode manifest proofs certificate : String)
    (caches : Option System.FilePath := none) (stage : Bool := false) : IO UInt32 := do
  if stage && (mode != "prove" || caches.isNone) then
    throw <| IO.userError "--stage: expected prove with --cache DIRECTORY"
  let s ← Session.read manifest proofs caches
  match mode with
  | "prove" =>
    let cert ← s.prove proofs caches (verify := !stage) (unchecked := stage)
    IO.FS.writeBinFile certificate (writeImageStreamed (envelope s.format s.profile s.program cert))
  | "replay" =>
    let some saved := readImageShared (← IO.FS.readBinFile certificate)
      | throw <| IO.userError s!"{certificate}: malformed certificate image"
    let cert ← IO.ofExcept (certificateOf s.format s.profile s.program saved)
    unless (GebMirror.Metalogic.«Authoring.replay» s.program s.input cert).label == 1 do
      throw <| IO.userError s!"{proofs}: certificate does not prove these statements"
  | _ => throw <| IO.userError "expected prove or replay"
  IO.println s!"{proofs}: {mode} accepted; examples checked"
  return 0

/-- Transport a certificate to the program of a manifest: a certificate produced against
another compiled program, of the same format, theory and profile, is read with the definitions
its declarations name at their places in this program, by the definitions' names
({lit}`Authoring.transport`), and is written, beside this program, only where it then replays
against the development. The transport decides nothing: a definition that this program does not
declare, or defines otherwise than the certificate's derivations unfold it, leaves a development
that does not replay, and an existing output in place. -/
def transport (manifest proofs certificate output : String) : IO UInt32 := do
  let s ← Session.read manifest proofs
  let some saved := readImageShared (← IO.FS.readBinFile certificate)
    | throw <| IO.userError s!"{certificate}: malformed certificate image"
  let (source, cert) ← IO.ofExcept (savedOf s.format s.profile saved)
  let cert := if decide (source = s.program) then cert
    else GebMirror.Metalogic.«Authoring.transport» s.program source cert
  unless (GebMirror.Metalogic.«Authoring.replay» s.program s.input cert).label == 1 do
    throw <| IO.userError
      s!"{proofs}: the certificate does not prove these statements in this program"
  IO.FS.writeBinFile output (writeImage (envelope s.format s.profile s.program cert))
  IO.println s!"{proofs}: transport accepted; examples checked"
  return 0

/-- Check a file and write nothing: a proof document, one whose text holds a form
{lit}`(proofs V …)`, is proved against the program it names, and any other file is compiled as
{name}`GebHost.Compiler.checkSource` compiles a source. With a directory of caches a proof
document's development is resumed from its cache there, the one file written beside the kept
states of its program's layers ({name}`GebHost.Layers.bundle`), and the
certificate found is not replayed: the declarations taken from the cache are those an earlier
run checked, and the others are checked as they are found. -/
def checkFile (file : String) (caches : Option System.FilePath := none) : IO UInt32 := do
  let proofs := match Locate.locate (Command.chars (← IO.FS.readBinFile file)) with
    | .ok items => items.any (Locate.headIs kwProofs)
    | .error _ => false
  if proofs then
    let s ← Session.read (← manifestOf file).toString file caches
    discard <| s.prove file caches (verify := caches.isNone)
    return 0
  else Compiler.checkSource Compiler.checked file caches

end GebHost.Authoring

end
