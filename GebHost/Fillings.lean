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

The search builds terms from visible variables, datatype constructors and functions
in order of increasing application depth. A named hole has one filling across its occurrences and
instances. Each trial fills all the holes together, compiles the program and checks its examples.
The result describes edits to the input revision. The search writes no source files.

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

/-- A source head with its explicit type arguments and one entry per term argument. -/
structure Family (α : Type) where
  /-- The local function or constructor, including any explicit constructor type arguments. -/
  head : List String
  /-- The term arguments in source order. -/
  fields : List α

/-- A finite family of candidate terms, indexed without expanding its Cartesian products. -/
structure Candidates where
  /-- Number of available indices, capped at one beyond the trial budget. -/
  size : Nat
  /-- The selected source term and its application depth. -/
  term : Nat → Option (String × Nat)

/-- Index a product in mixed radix, with its first coordinate varying fastest. -/
def coordinates {α : Type} (xs : List α) (size : α → Nat) (index : Nat) : Option (List Nat) := do
  let (rest, digits) ← xs.foldlM (init := (index, [])) fun (i, ds) x ↦ do
    let n := size x
    guard (n != 0)
    return (i / n, i % n :: ds)
  guard (rest == 0)
  return digits.reverse

/-- Index the variables, followed by the argument products for each head in order. -/
def candidates (limit : Nat) (locals : List String) (fs : List (Family Candidates)) : Candidates :=
  let counted := fs.map fun f ↦
    (f.fields.foldl (fun n field ↦ min limit (n * field.size)) 1, f)
  ⟨min limit (locals.length + (counted.map Prod.fst).sum), fun index ↦ do
    if let some name := locals[index]? then return (name, 0)
    let mut i := index - locals.length
    for (size, f) in counted do
      if i < size then
        let ds ← coordinates f.fields Candidates.size i
        let (args, depths) := (← (f.fields.zip ds).mapM fun (field, d) ↦ field.term d).unzip
        let term := match f.head ++ args with
          | [x] => x
          | xs => "(" ++ " ".intercalate xs ++ ")"
        return (term, depths.foldl max 0 + 1)
      i := i - size
    none⟩

/-- Source scopes and the constructor names of each flat datatype instance in declaration order.
Both come from the module elaborator used by navigation. -/
structure Index where
  /-- The source scopes. -/
  scopes : Navigation.State := {}
  /-- Constructor names in marker order, indexed by the flat name of their datatype. -/
  datatypes : List (Ident × List Ident) := []
  /-- The checked arrow types of named source definitions, in declaration order. -/
  functions : List (Ident × Tree) := []

/-- Index the checked types of the definitions. A hole's own typing environment contains only
the names already mentioned by its declaration. Template checks have their own environments. -/
def functionTypes (forms : List SExp) (names : List Ident) : List (Ident × Tree) := Id.run do
  let tx : SExp → Tree := RoseTree.elim fun a cs ↦
    match a with
    | some n => mk 1 (nameTree n).children
    | none => mk 2 cs
  let expanded := GebBoot.«Datatype.expandTyped» (forms.map tx)
  let check (env : DatatypeTyping.Env) (fs : List Tree) :=
    (DatatypeTyping.rejectedFrom GebBoot.«Typing.checkStep» (·.2.label == 1) (fun s _ ↦ s.1)
      fs (env, leaf 0)).1.1
  let mut env := GebBoot.«Typing.env0»
  let mut templates := []
  for f in GebBoot.«Datatype.markersFirst» expanded.2 do
    if f.label == 15 then
      templates := ((check env f.children).2.1.drop env.2.1.length) :: templates
    else env := check env [f]
  let types := (env.2.1 ++ templates.flatten).filterMap fun e ↦ do
    let [n, ty] := e.children | none
    guard (DatatypeTyping.arrowParts ty).isSome
    return (← ofNameTree n, ty)
  return names.eraseDups.filterMap fun n ↦ (types.lookup n).map (n, ·)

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
  let defs := forms.filterMap fun f ↦ do
    guard (f.children.head?.any fun k ↦ isKw k "def" || isKw k "defn")
    return ← (← f.children[1]?).label
  return ⟨st, ds, functionTypes st.elaboration.out defs⟩

/-- Source spellings of a flat name in scope, shortest first. Template bodies are indexed
under their source prefix and checked under the prefix containing the reserved {lit}`%generic`. -/
def spellings (vis : Visible) (flatName : Ident) : List Ident :=
  let name := ("".intercalate ((String.ofList flatName).splitOn "%generic")).toList
  let names := vis.filterMap fun (n, fl) ↦ if fl == flatName || fl == name then some n else none
  names.eraseDups.mergeSort fun a b ↦ a.length ≤ b.length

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

/-- Constructors visible at a source occurrence, indexed by the expanded type form of the
requested result. The marker gives each fixed field's type and the variadic list element type. -/
def constructors (index : Index) (site : Site) : Tree → List (Family Tree) := Id.run do
  let (h, path, span) := site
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
  let globalAliases := index.scopes.elaboration.abbrs.flatMap fun (n, ty) ↦
    (spellings vis n).map (spellOf ty, ·)
  return fun raw ↦ Id.run do
    unless raw.label == 1 do return []
    let some dataName := ofNameTree (mk 0 raw.children) | return []
    let some names := index.datatypes.lookup dataName | return []
    let marker := GebBoot.«Typing.markerCtors» (GebBoot.«Typing.envMs» h.env) raw
    let args := ((useOf? dataName).map (·.2.1)).getD []
    let some args := args.mapM (typeArgument vis (subs ++ globalAliases)) | return []
    return (names.zip marker.2).flatMap fun (name, spec) ↦ Id.run do
      let [_, fixed, rest, tail] := spec.children | return []
      let head := ((useOf? name).map (·.1)).getD name
      let fields := if rest.label == 0 then fixed.children else
        fixed.children ++ [mk 2 [mk 1 GebBoot.«Reader.kwList».children, tail]]
      return (spellings vis head).filterMap fun n ↦
        if h.locals.any (·.1.toList == n) then none else
          some ⟨spell (String.ofList n) :: args, fields⟩

/-- Each nonempty application prefix of a function, with its result and argument types. -/
def applications (head : List String) (ty : Tree) : List (Tree × Family Tree) :=
  let args := (DatatypeTyping.domains ty).map DatatypeTyping.typeForm
  (List.range' 1 args.length).filterMap fun arity ↦ do
    let result ← DatatypeTyping.codomainAfter ty arity
    return (DatatypeTyping.typeForm result, ⟨head, args.take arity⟩)

/-- A common head spelling, with each argument's expected types across its occurrences. -/
def commonHeads (rules : List (List (Family Tree))) : List (Family (List Tree)) :=
  (rules.head?.getD []).filterMap fun f ↦
    (rules.drop 1).foldlM (fun acc fs ↦ do
      let other ← fs.find? fun g ↦ g.head == f.head && g.fields.length == f.fields.length
      return { acc with fields := acc.fields.zipWith (fun ts t ↦ ts ++ [t]) other.fields })
      (⟨f.head, f.fields.map ([·])⟩ : Family (List Tree))

/-- The local and named functions available at a source occurrence, in search order. -/
def functionRules (index : Index) (site : Site) : List (Tree × Family Tree) :=
  let (h, path, span) := site
  let vis := (index.scopes.focusAt path span.start).available
  let bound := h.locals.flatMap fun (n, ty) ↦ applications [spell n] ty
  bound ++ index.functions.flatMap fun (flatName, ty) ↦
    (spellings vis flatName).flatMap fun n ↦
      if h.locals.any (·.1.toList == n) then [] else applications [spell (String.ofList n)] ty

/-- Build one named hole's choices to a given application depth. Intersect the source grammar
before counting products. The first obligation at a generic occurrence supplies the source type
arguments, and the completed edit is checked in all its instances. -/
def choices (index : Index) (sites : List Site) (limit : Nat) : Nat → Candidates := Id.run do
  let occurrences := sites.eraseDupsBy (fun a b ↦ a.2 == b.2)
  let heads := occurrences.map fun (site : Site) ↦
    let ctors := constructors index site
    let apps := functionRules index site
    fun t ↦ ctors t ++ apps.filterMap fun (result, f) ↦
      if DatatypeTyping.same result t then some f else none
  let locals := occurrences.map fun s ↦
    s.1.locals.map fun (n, ty) ↦ (spell n, DatatypeTyping.typeForm ty)
  let commonLocals (names : List (List String)) :=
    (names.head?.getD []).filter fun n ↦ names.all (·.contains n)
  let rootVars := commonLocals (sites.map fun s ↦ s.1.candidates.map spell)
  let some targets := occurrences.mapM (fun s ↦ s.1.expected.map DatatypeTyping.typeForm)
    | return fun _ ↦ candidates limit [] []
  let fieldLocals (ts : List Tree) := commonLocals (locals.zipWith (fun ctx t ↦ ctx.filterMap
    fun (n, ty) ↦ if DatatypeTyping.same ty t then some n else none) ts)
  let Cache := List ((Nat × List Tree) × Candidates)
  let expand (children : List Tree → StateM Cache Candidates) (ts : List Tree) :
      StateM Cache (List (Family Candidates)) := do
    let shared := commonHeads (heads.zipWith (fun f t ↦ f t) ts)
    shared.mapM fun f ↦ do return ⟨f.head, ← f.fields.mapM children⟩
  let choicesAt := Nat.rec (motive := fun _ ↦ List Tree → StateM Cache Candidates)
    (fun ts ↦ pure (candidates limit (fieldLocals ts) []))
    (fun depth smaller ts ↦ do
      if let some (_, saved) := (← get).find? (fun ((d, types), _) ↦
          d == depth && types.isEqv ts DatatypeTyping.same) then return saved
      let result := candidates limit (fieldLocals ts) (← expand smaller ts)
      modify (((depth, ts), result) :: ·)
      return result)
  return fun depth ↦ match depth with
    | 0 => candidates limit rootVars []
    | d + 1 => candidates limit rootVars ((expand (choicesAt d) targets).run' [])

/-- An assignment and its maximum application depth, indexed in the product of hole choices. -/
def assignment (options : List (String × Candidates)) (index : Nat) :
    Option (List (String × String) × Nat) := do
  let ds ← coordinates options (fun (_, cs) ↦ cs.size) index
  let (bindings, depths) := (← (options.zip ds).mapM fun ((name, cs), i) ↦ do
    let (term, depth) ← cs.term i
    return ((name, term), depth)).unzip
  return (bindings, depths.foldl max 0)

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
def suggest (manifest : System.FilePath) (budget : Nat) (depth := 2) : IO Lean.Json := do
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
  let index ← if depth > 0 then IO.ofExcept (indexSources sources) else pure {}
  let holes := (sites.map (·.1.name)).eraseDups.map fun name ↦
    (name, choices index (sites.filter (·.1.name == name)) (budget + 1))
  let parts := sources.map fun (s, d) ↦ prepare s d sites
  let mut tried := 0
  -- Try all shallow assignments first. Each subsequent level contributes exactly its depth.
  for level in [min 1 depth : depth + 1] do
    let options := holes.map fun (name, atDepth) ↦ (name, atDepth level)
    if budget == 0 && options.all (0 < ·.2.size) then return report "budget" 0
    for i in [:budget + 1] do
      let some (bindings, used) := assignment options i | break
      if level > 1 && used < level then continue
      if tried == budget then return report "budget" tried
      tried := tried + 1
      let some trial := parts.mapM (· bindings) | continue
      let filled := trial.foldl (fun acc (part, _) ↦ (acc ++ part).push 10) ByteArray.empty
      let state := Layers.advance Layers.State.start filled
      let bundle := state.bind Layers.State.bundle <|> Compiler.checkedBundle (ofBytes filled)
      if let some b := bundle then
        IO.ofExcept (m.checkEntries (Compiler.definedNames b))
        if (← Authoring.firstFailedExample filled state notes).isNone then
          return report "found" tried (trial.flatMap Prod.snd)
  return report "no-match" tried

end GebHost.Fillings
