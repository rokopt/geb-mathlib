#!/usr/bin/env bash
# Search a temporary copy of the library and compile the edits against its original examples.
set -euo pipefail
cd "$(dirname "$0")/../.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lake build geb-author
python3 - <<'PY'
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

author = Path('.lake/build/bin/geb-author').resolve()
with tempfile.TemporaryDirectory() as directory:
    root = Path(directory) / 'library'
    shutil.copytree('library', root)
    manifest = root / 'library.manifest'
    path = root / 'Optional.geb'
    original = path.read_text()
    sketch = original.replace('((some A x) x)', '((some A x) ?present)').replace(
        '((none A) d)', '((none A) (hole absent))')
    assert sketch.count('?present') == sketch.count('(hole absent)') == 1
    path.write_text(sketch)

    def suggest(budget, *depth):
        return json.loads(subprocess.check_output([author, 'suggest', manifest, str(budget),
                                                   *map(str, depth)]))

    def apply(text, edits, file=path):
        data = text.encode()
        lines = data.splitlines(keepends=True)
        for edit in sorted(edits, key=lambda e: e['span'], reverse=True):
            assert Path(edit['file']) == file
            line, col, end_line, end_col = edit['span']
            start = sum(map(len, lines[:line-1])) + col-1
            end = sum(map(len, lines[:end_line-1])) + end_col
            data = data[:start] + edit['replacement'].encode() + data[end:]
        return data.decode()

    result = suggest(2)
    assert result['status'] == 'found' and path.read_text() == sketch, result
    assert {e['hole']: e['replacement'] for e in result['edits']} == {
        'absent': 'd', 'present': 'x'}
    filled = apply(sketch, result['edits'])
    assert filled == original
    path.write_text(filled)
    subprocess.run([author, 'compile', manifest, root / 'filled.img'], check=True)
    assert suggest(0)['status'] == 'complete'

    # Theorems as the specification, every example of Optional.orElse removed: those of
    # Datatypes.proofs.geb, which name it, select x and d, and a filling returning d in both
    # branches, which no example rejects, is not reported. A document naming no definition
    # holding a hole specifies nothing.
    proofs = root / 'Datatypes.proofs.geb'
    lists = root / 'Lists.geb'
    original_lists = lists.read_text()

    def unexampled(text):
        start = 0
        while (start := text.find('(note', start)) >= 0:
            depth = 0
            for end in range(start, len(text)):
                depth += (text[end] == '(') - (text[end] == ')')
                if depth == 0:
                    break
            if 'Optional.orElse' in text[start:end + 1]:
                text = text[:start] + text[end + 1:]
            else:
                start = end + 1
        return text

    bare = unexampled(sketch)
    assert '(example' not in bare
    lists.write_text(unexampled(original_lists))
    assert 'Optional.orElse' not in lists.read_text()
    path.write_text(bare)
    result = suggest(50, 2, proofs)
    assert result['status'] == 'found' and result['tried'] == 1, result
    assert result['theorems'] == ['or-else-some', 'or-else-none'], result
    assert {e['hole']: e['replacement'] for e in result['edits']} == {
        'absent': 'd', 'present': 'x'}
    path.write_text(bare.replace('?present', 'd'))
    assert suggest(50, 2)['status'] == 'found'
    rejected = suggest(50, 2, proofs)
    assert rejected['status'] == 'no-match' and rejected['tried'] == 1, rejected
    unnamed = subprocess.run([author, 'suggest', manifest, '50', '2', root / 'Trees.proofs.geb'],
                             capture_output=True, text=True)
    assert unnamed.returncode == 1 and 'names Optional.orElse' in unnamed.stderr, unnamed
    path.write_text(original)
    lists.write_text(original_lists)
    complete = suggest(0, 2, proofs)
    assert complete['status'] == 'complete' and 'theorems' in complete, complete
    path.write_text(sketch)

    # Try a well-typed but wrong variable first. The existing some example must reject it.
    harder = sketch.replace('?present', '(let wrong A d ?present)')
    path.write_text(harder)
    short = suggest(1)
    assert short['status'] == 'budget' and short['tried'] == 1 and not short['edits'], short
    result = suggest(2)
    assert result['revision'] == short['revision']
    assert result['status'] == 'found' and result['tried'] == 2, result
    assert '(let wrong A d x)' in apply(harder, result['edits'])

    # The repeated name must choose a single variable in scope at both sites. Only d is
    # available in the none case, and returning it in the some case fails an example.
    path.write_text(sketch.replace('absent', 'present'))
    shared = suggest(50)
    assert shared['status'] == 'no-match' and shared['tried'] == 1 and not shared['edits'], shared
    assert shared['revision'] != short['revision']

    # A shadowing binder hides x even when the outer x has exactly the requested type.
    path.write_text(sketch.replace('?present', '(let x Unit unit ?present)'))
    shadowed = suggest(10)
    assert shadowed['status'] == 'no-match' and shadowed['tried'] == 1, shadowed

    # Keep opaque notes out of the search and escape unusual source binders.
    unusual = sketch.replace('(some A x)', '(some A "two words")').replace(
        '(note (example', '(note (future (hole present)) (example')
    path.write_text(unusual)
    result = suggest(2)
    assert result['status'] == 'found', result
    fixed = apply(unusual, result['edits'])
    assert '((some A "two words") "two words")' in fixed and '(future (hole present))' in fixed
    path.write_text(fixed)
    subprocess.run([author, 'compile', manifest, root / 'quoted.img'], check=True)

    # Restore Optional and ask for both Option constructors in the generic definition of nth.
    path.write_text(original)
    lists = root / 'Lists.geb'
    original_lists = lists.read_text()
    sketch_nth = original_lists.replace('      (none A)\n', '      ?empty\n').replace(
        '(lam ((x A) (r (List A))) (some A x))', '(lam ((x A) (r (List A))) ?present)')
    assert sketch_nth.count('?empty') == sketch_nth.count('?present') == 1
    lists.write_text(sketch_nth)
    short = suggest(1)
    assert short['status'] == 'budget' and short['tried'] == 1 and not short['edits'], short
    result = suggest(20)
    assert result['status'] == 'found' and lists.read_text() == sketch_nth, result
    assert apply(sketch_nth, result['edits'], lists) == original_lists
    lists.write_text(original_lists)
    assert suggest(0)['status'] == 'complete'

    # In the generic body of map, only f takes the head's type A to the required type B.
    sketch_map = original_lists.replace('(cons (f x) r)', '(cons ?mapped r)')
    assert sketch_map.count('?mapped') == 1
    lists.write_text(sketch_map)
    assert suggest(1, 0)['status'] == 'no-match'
    result = suggest(1, 1)
    assert result['status'] == 'found' and result['tried'] == 1, result
    mapped = apply(sketch_map, result['edits'], lists)
    assert mapped == original_lists and lists.read_text() == sketch_map
    lists.write_text(mapped)
    assert suggest(0)['status'] == 'complete'

    # A client's examples constrain both choices in its dependency. The edits must preserve token
    # boundaries when an atom and two parenthesized holes touch, including across lines.
    profile = '(edition 0) (document (syntax authoring 0) (schema 0) (prose verso 0))'
    (root / 'pick.manifest').write_text(f'(program pick {profile} (sources Pick.geb) (entries))')
    manifest.write_text(f'(program use {profile} (layers (pick (manifest pick.manifest)) '
                        '(use Use.geb)) (entries Pick.select))')
    pick = root / 'Pick.geb'
    pick.write_text('(module Pick (export select) (defn select ((f T) (a T) (b T)) T '
                    '(if f(hole first T)(hole\nsecond T))))')
    (root / 'Use.geb').write_text('(note (example (Pick.select 1 4 7) 4) '
                                  '(example (Pick.select 0 4 7) 7))\n(def use 0)')
    zero = suggest(0)
    assert zero['status'] == 'budget' and zero['tried'] == 0 and not zero['edits'], zero
    result = suggest(27)
    assert result['status'] == 'found', result
    assert {e['hole']: e['replacement'].strip() for e in result['edits']} == {
        'first': 'a', 'second': 'b'}
    pick.write_text(apply(pick.read_text(), result['edits'], pick))
    subprocess.run([author, 'compile', manifest, root / 'pick.img'], check=True)
    pick.write_text('(module Pick (export select) (defn select ((u Unit)) T (hole missing T)))')
    empty = suggest(1)
    assert empty['status'] == 'no-match' and empty['tried'] == 0 and not empty['edits'], empty

    # Only the qualified import exports a usable constructor. A variadic field takes a List,
    # and a source name with whitespace must remain a single atom in the constructed term.
    manifest.write_text(f'(program build {profile} (sources Pick.geb Use.geb) (entries Use.wrap))')
    pick.write_text('(module Pick (export Packet packet) '
                    '(data Packet (hidden T & T) (packet T & T)))')
    use = root / 'Use.geb'
    use.write_text('(module Use (import Pick as P) (export wrap) '
                   '(note (example (rep (Use.wrap 7 (cons 8 (nil T)))) (quote (1 (7) (8))))) '
                   '(defn wrap (("tag byte" T) (tail (List T))) P.Packet ?packet))')
    result = suggest(1)
    assert result['status'] == 'found' and result['tried'] == 1, result
    assert result['edits'][0]['replacement'] == '(P.packet "tag byte" tail)', result
    use.write_text(apply(use.read_text(), result['edits'], use))
    assert suggest(0)['status'] == 'complete'

    # Two occurrences must accept exactly the same field variables. A shadowing binder
    # changes the type of one field, and the only other constructor is private.
    shared = ('(module Use (import Pick as P) (export wrap) '
              '(defn wrap ((x T) (xs (List T))) P.Packet '
              '(if x ?result (let x Unit unit ?result))))')
    use.write_text(shared)
    result = suggest(10)
    assert result['status'] == 'no-match' and result['tried'] == 0, result
    use.write_text(shared.replace('let x Unit unit', 'let y Unit unit'))
    result = suggest(1)
    assert result['status'] == 'found' and len(result['edits']) == 2, result
    assert all(e['replacement'] == '(P.packet x xs)' for e in result['edits'])

    # The source type parameter is named differently from the datatype's parameter. Its
    # opaque instance and a concrete use must admit the same polymorphic source edit.
    manifest.write_text(f'(program build {profile} (sources Pick.geb Use.geb) (entries Use.concrete))')
    pick.write_text('(module Pick (export Box box) (data (Box Element) (box Element)))')
    use.write_text('(module Use (import Pick as P) (export concrete) '
                   '(defn (wrap Value) (("field one" Value)) (P.Box Value) ?result) '
                   '(note (example (rep Use.concrete) (quote (0 (7))))) '
                   '(def concrete (wrap T 7)))')
    result = suggest(1)
    assert result['status'] == 'found' and len(result['edits']) == 1, result
    assert result['edits'][0]['replacement'] == '(P.box Value "field one")', result
    use.write_text(apply(use.read_text(), result['edits'], use))
    assert suggest(0)['status'] == 'complete'

    # The public result alias hides the datatype's name, and its field type is private.
    # The generic constructor is exported and its type argument has a public spelling.
    pick.write_text('(module Pick (export Public Wrap box) (data Hidden (secret)) '
                    '(deftype Public Hidden) (data (Box E) (box E)) (deftype Wrap (Box Public)))')
    use.write_text('(module Use (import Pick as P) (export concrete) '
                   '(defn concrete ((v P.Public)) P.Wrap ?result))')
    result = suggest(1)
    assert result['status'] == 'found', result
    use.write_text(apply(use.read_text(), result['edits'], use))
    assert suggest(0)['status'] == 'complete'

    # One spelling must work in both branches. Shadowing removes w from the second site.
    pick.write_text('(module Pick (export Box box) (data (Box E) (box E)))')
    nested = ('(module Use (import Pick as P) (export concrete) '
              '(defn (wrap A) ((v A) (w A) (b T)) (P.Box (P.Box A)) '
              '(if b ?out (let w Unit unit ?out))) '
              '(note (example (rep Use.concrete) (quote (0 (0 (7)))))) '
              '(def concrete (wrap T 7 9 0)))')
    use.write_text(nested)
    assert suggest(10, 1)['status'] == 'no-match'
    result = suggest(1)
    assert result['status'] == 'found' and result['tried'] == 1, result
    assert [e['replacement'] for e in result['edits']] == ['(P.box (P.Box A) (P.box A v))'] * 2
    use.write_text(apply(nested, result['edits'], use))
    assert suggest(0)['status'] == 'complete'

    # A recursive constructor consumes depth. Each assignment consumes budget once even if
    # it can be formed at several depths.
    recursive = ('(module Use (export concrete) (data Count (zero) (inc Count)) '
                 '(note (example (rep Use.concrete) (quote (1 (1 (0)))))) '
                 '(defn concrete () Count ?value))')
    use.write_text(recursive)
    assert suggest(0, 0)['status'] == 'no-match'
    assert suggest(1)['status'] == 'budget'
    shallow = suggest(2)
    assert shallow['status'] == 'no-match' and shallow['tried'] == 2, shallow
    assert suggest(2, 3)['status'] == 'budget'
    result = suggest(3, 3)
    assert result['status'] == 'found' and result['tried'] == 3, result
    assert result['edits'][0]['replacement'] == '(inc (inc zero))'
    use.write_text(apply(recursive, result['edits'], use))
    assert suggest(0)['status'] == 'complete'

    # The two fields make a product of nested choices. Only the second assignment passes.
    paired = ('(module Use (export concrete) (data Bit (off) (on)) (data Bits (both Bit Bit)) '
              '(note (example (rep Use.concrete) (quote (0 (1) (0))))) '
              '(defn concrete () Bits ?bits))')
    use.write_text(paired)
    assert suggest(0)['status'] == 'budget'
    assert suggest(1)['status'] == 'budget'
    result = suggest(2)
    assert result['status'] == 'found' and result['tried'] == 2, result
    assert result['edits'][0]['replacement'] == '(both on off)'

    # A private nullary constructor cannot terminate a nested chain at this occurrence.
    pick.write_text('(module Pick (export Loop again Outer outer) '
                    '(data Loop (hidden) (again Loop)) (data Outer (outer Loop)))')
    use.write_text('(module Use (import Pick as P) (export concrete) (defn concrete () P.Outer ?v))')
    empty = suggest(1, 6)
    assert empty['status'] == 'no-match' and empty['tried'] == 0, empty

    # Curried functions can provide a value or a function waiting for its remaining argument.
    curried = ('(module Use (export concrete) '
               '(defn (call A B C) (("use f" (Arrow A (Arrow B C))) (x A) (y B)) C ?full) '
               '(defn (part A B C) ((f (Arrow A (Arrow B C))) (x A)) (Arrow B C) ?partial) '
               '(note (example Use.concrete 10)) '
               '(def concrete (let plus (Arrow T (Arrow T T)) (lam ((x T) (y T)) (add x y)) '
               '(add (call T T T plus 1 2) ((part T T T plus 3) 4)))))')
    use.write_text(curried)
    result = suggest(1, 1)
    assert result['status'] == 'found' and result['tried'] == 1, result
    assert {e['hole']: e['replacement'] for e in result['edits']} == {
        'full': '("use f" x y)', 'partial': '(f x)'}
    use.write_text(apply(curried, result['edits'], use))
    assert suggest(0)['status'] == 'complete'

    # A function can need a datatype constructor even when its own result is a kernel type.
    pick.write_text('(module Pick (export Bit off on) (data Bit (off) (on)))')
    mixed = ('(module Use (import Pick as P) (export concrete) '
             '(defn select ((f (Arrow P.Bit T))) T ?out) '
             '(note (example Use.concrete 1)) '
             '(def concrete (select (lam ((b P.Bit)) (rep b)))))')
    use.write_text(mixed)
    assert suggest(2, 1)['status'] == 'no-match'
    # Both P.off and Pick.off precede P.on and fail the example.
    assert suggest(2)['status'] == 'budget'
    result = suggest(3)
    assert result['status'] == 'found' and result['tried'] == 3, result
    assert result['edits'][0]['replacement'] == '(f P.on)', result
    use.write_text(apply(mixed, result['edits'], use))
    assert suggest(0)['status'] == 'complete'

    # x fails the example. Both P.off and (f x) pass, and the constructor is tried first.
    use.write_text('(module Use (import Pick as P) (export concrete) '
                   '(note (example (rep (Use.concrete (lam ((b Pick.Bit)) Pick.off) Pick.on)) 0)) '
                   '(defn concrete ((f (Arrow P.Bit P.Bit)) (x P.Bit)) P.Bit ?out))')
    assert suggest(1, 1)['status'] == 'budget'
    result = suggest(2, 1)
    assert result['status'] == 'found' and result['tried'] == 2, result
    assert result['edits'][0]['replacement'] == 'P.off', result

    # Both occurrences need the same function in the argument of g.
    composed = ('(module Use (export concrete) (defn (compose A B C) '
                '((f (Arrow A B)) (g (Arrow B C)) (x A) (b T)) C '
                '(if b ?out (let f Unit unit ?out))) '
                '(note (example Use.concrete 8)) '
                '(def concrete (compose T T T (lam ((n T)) (add n 1)) (lam ((n T)) n) 7 0)))')
    use.write_text(composed)
    empty = suggest(1)
    assert empty['status'] == 'no-match' and empty['tried'] == 0, empty
    use.write_text(composed.replace('let f Unit', 'let u Unit'))
    result = suggest(1)
    assert result['status'] == 'found' and result['tried'] == 1, result
    assert [e['replacement'] for e in result['edits']] == ['(g (f x))'] * 2

    # A shadowed short spelling leaves its qualified spelling. A later definition and an
    # unexported function cannot supply an argument, even when their types match exactly.
    pick.write_text('(module Pick (export choose) (def hidden (lam ((x T)) (add x 2))) '
                    '(def choose (lam ((x T)) (add x 1))))')
    scoped = ('(module Use (import Pick) (export concrete) '
              '(note (example (Use.concrete 7) 8)) '
              '(defn concrete ((x T)) T (let choose Unit unit ?answer)) '
              '(defn later ((x T)) T (add x 2)))')
    use.write_text(scoped)
    result = suggest(2, 1)
    assert result['status'] == 'found' and result['edits'][0]['replacement'] == '(Pick.choose x)', result
    use.write_text(scoped.replace('(Use.concrete 7) 8', '(Use.concrete 7) 9'))
    result = suggest(10, 1)
    assert result['status'] == 'no-match' and result['tried'] == 2, result

    # The imported generic has no prior use at these arguments. Its nested result determines
    # B, and the caller's binders supply A. Both must be printed in the generic caller's scope.
    pick.write_text('(module Pick (export Box box inject) (data (Box E) (box E)) '
                    '(def (inject A B) (lam ((g (Arrow A B)) (x A)) (box B (g x)))))')
    generic = ('(module Use (import Pick as P) (export concrete) '
               '(defn (wrap X Y) ((f (Arrow X (P.Box Y))) (v X)) (P.Box (P.Box Y)) ?out) '
               '(note (example (rep Use.concrete) (quote (0 (0 (7)))))) '
               '(def concrete (wrap T T (lam ((n T)) (P.box T n)) 7)))')
    use.write_text(generic)
    result = suggest(1, 1)
    assert result['status'] == 'found', result
    assert result['edits'][0]['replacement'] == '(P.inject X (P.Box Y) f v)', result
    use.write_text(apply(generic, result['edits'], use))
    assert suggest(0)['status'] == 'complete'

    # A partial application must name a private type by its public alias at the call site.
    pick.write_text('(module Pick (export Public Box pack) (data Hidden (secret)) '
                    '(deftype Public Hidden) (data (Box E) (box E)) '
                    '(defn (pack E) ((x E) (u Unit)) (Box E) (box E x)))')
    partial = ('(module Use (import Pick as P) (export concrete) '
               '(defn concrete ((x P.Public)) (Arrow Unit (P.Box P.Public)) ?fun))')
    use.write_text(partial)
    result = suggest(1, 1)
    assert result['status'] == 'found', result
    assert result['edits'][0]['replacement'] == '(P.pack P.Public x)', result
    use.write_text(apply(partial, result['edits'], use))
    assert suggest(0)['status'] == 'complete'

    # A repeated type parameter must agree at both positions before a trial consumes budget.
    pick.write_text('(module Pick (export dup) (defn (dup A) ((x A)) (Prod A A) (pair x x)))')
    use.write_text('(module Use (import Pick) (export concrete) '
                   '(defn concrete ((x T)) (Prod T Unit) ?out))')
    result = suggest(0, 1)
    assert result['status'] == 'no-match' and result['tried'] == 0, result

    # The intermediate type occurs only in a visible helper's result. It becomes the generic
    # call's explicit type argument when the helper fills that call's argument at depth two.
    pick.write_text('(module Pick (export make consume) (deftype Pair (Prod Unit Unit)) '
                    '(defn make ((u Unit)) (Arrow Pair Pair) (lam ((x Pair)) x)) '
                    '(defn (consume E) ((f (Arrow E E))) T 7))')
    nested_call = ('(module Use (import Pick as P) (export concrete) '
                   '(note (example (Use.concrete unit) 7)) (defn concrete ((u Unit)) T ?out))')
    use.write_text(nested_call)
    assert suggest(1, 1)['status'] == 'no-match'
    result = suggest(1, 2)
    assert result['status'] == 'found', result
    assert result['edits'][0]['replacement'] == '(P.consume (Prod Unit Unit) (P.make u))', result

    # Each of ten type parameters admits several choices. Only the first branch has a list.
    # Intersect the spellings before indexing their product, even with a one-trial budget.
    params = [f'A{i}' for i in range(10)]
    binders = ' '.join(f'(v{i} {p})' for i, p in enumerate(params))
    pick.write_text('(module Pick (export Result finish) (data Result (yes)) '
                    f'(defn (finish {" ".join(params)}) ({binders}) Result yes))')
    use.write_text('(module Use (import Pick as P) (export concrete) '
                   '(defn concrete ((x T) (u Unit)) P.Result '
                   '(if x (let ys (List T) (nil T) ?result) ?result)))')
    result = suggest(1, 1)
    assert result['status'] == 'found' and result['tried'] == 1, result
    expected = '(P.finish' + ' T' * 10 + ' x' * 10 + ')'
    assert [e['replacement'] for e in result['edits']] == [expected] * 2, result

    # Search the downstream manifest with its library layer, then check the applied byte edit.
    client = Path(directory) / 'client'
    template = Path('examples/client')
    shutil.copytree('library', client / 'geb/library')
    for source in template.glob('*.geb'):
        shutil.copy(source, client)
    manifest = client / 'client.manifest'
    shutil.copy(template / 'client.manifest', manifest)

    def recover(file, call):
        original = file.read_text()
        assert original.count(call) == 1
        sketch = original.replace(call, '?missing')
        file.write_text(sketch)
        result = suggest(32, 1)
        assert result['status'] == 'found' and file.read_text() == sketch, result
        fixed = apply(sketch, result['edits'], file)
        assert fixed == original, result
        file.write_text(fixed)
        assert suggest(0)['status'] == 'complete'

    recover(client / 'Upgrade.geb', '(contents xs)')
    recover(client / 'Client.geb', '(reverse T xs)')

print('test-fillings: bounded typed fillings, example selection and downstream edits passed')
PY
