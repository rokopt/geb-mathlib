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

    def suggest(budget):
        return json.loads(subprocess.check_output([author, 'suggest', manifest, str(budget)]))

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

print('test-fillings: local-variable fillings, example selection, bounds and source edits passed')
PY
