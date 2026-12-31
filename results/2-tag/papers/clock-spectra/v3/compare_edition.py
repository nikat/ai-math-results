"""Read and compare the old public statements using the pinned Lean pretty-printer.

Use --previous with a second already-built topic tree to independently
regenerate the reference and measure source sizes. No version control is used.
"""
import argparse
import difflib
import json
import re
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
TOPIC = HERE.parents[2]
REFERENCE = HERE / 'v2-statements.txt'
GROUPS = {
    'Structure': 'Characters Third SectionLaw Classification Rigidity Primitive Signature Marks Fourth Lower Delay Sandwich TwoMarks',
    'Growth and routing': ('BlockGrowth Pump PairPump ProfileGrowth ProfileGrowthPowers '
                           'ProfileGrowthTrail CoupledCheck Ledger DecisionExamples Coverage'),
    'Exceptional identity': 'Exceptional PositiveIdentity',
    'Section counts': 'TraceCounts TraceWords TraceLattice StationaryDescent',
    'Signed orbits': 'Lift LiftCheck LiftList ShortLift',
    'Finite depth': 'TraceDepth TraceShort TracePairs TraceFive TraceExact',
    'Additional results': 'PrimitiveSpectrum PrimitiveForms ThreeCycle',
    'Finite criterion': 'SumSystem SumSearch SectionBound Periodicity',
    'Prescribed period': 'PrescribedPeriod Interleaving LevelActivity',
    'Maximal classes': 'Maximal TokenCover BoundedPowers LocalActions Alternating MaximalSharp MaximalPrice LiveStripe AlternatingForms Examples',
    'Root and reports': 'ClockSpectra',
}


def check(topic, names):
    if not (topic / '.lake/build/lib/lean/ClockSpectra.olean').is_file():
        raise SystemExit('Build ClockSpectra first in ' + str(topic))
    src = ('import ClockSpectra\nset_option format.width 50000\nset_option pp.fullNames true\n'
           + ''.join('#check ' + name + '\n' for name in names))
    proc = subprocess.run(['lake', 'env', 'lean', '--stdin'], cwd=topic,
                          input=src, text=True, stdout=subprocess.PIPE)
    if proc.returncode:
        raise SystemExit(proc.stdout)
    return proc.stdout


def compare(topic, names, reference):
    result = check(topic, names)
    if result != reference:
        delta = difflib.unified_diff(reference.splitlines(), result.splitlines(),
                                     'v2-statements.txt', str(topic))
        raise SystemExit('\n'.join(delta))
    print('Matched all', len(names), 'reference statements in', topic.name)


def sources(root):
    src = root / 'lean'
    files = [src / 'ClockSpectra.lean', *sorted((src / 'ClockSpectra').rglob('*.lean'))]
    result = {p.stem: p.read_bytes() for p in files}
    assert len(result) == len(files)
    return result


def size(data, names):
    blobs = [data[k] for k in names if k in data]
    return (len(blobs), sum(len(b.splitlines()) for b in blobs), sum(len(b) for b in blobs))


def imports(data, name):
    statements = re.findall(rb'^import (\S+)', data[name], re.M)
    assert all(st == b'Std' or st.startswith(b'ClockSpectra.') for st in statements)
    return {st.decode().split('.')[1] for st in statements if st != b'Std'}


def closure(data, roots):
    pending = list(roots)
    used = set()
    for name in pending:
        if name not in used:
            used.add(name)
            pending.extend(imports(data, name) - used)
    return used


def table_values(header):
    """Read the numerical cells in the corresponding comparison table."""
    s = (HERE / 'Comparison.md').read_text(encoding='utf-8')
    prefix = '| ' + header + ' |'
    assert s.count(prefix) == 1
    lines = s[s.index(prefix):].split('\n\n', 1)[0].splitlines()[2:]
    return [tuple(int(c.strip().strip('*').replace('−', '-').replace(',', ''))
                  for c in row.split('|')[2:-1]) for row in lines]


def measured(a, b):
    return a[1], b[1], b[1]-a[1], b[2]-a[2]


def verify_table(header, rows):
    actual = table_values(header)
    if rows != actual:
        raise SystemExit(f'Stale data in Comparison.md, {header}\nMeasured {rows}\nFound {actual}')
    print('Verified', len(rows), 'rows in Comparison.md for', header)


def compare_imports(old, new):
    """Compare modules reached by the same entry points, counting each once."""
    assert closure(old, ['ClockSpectra']) == set(old)
    assert closure(new, ['ClockSpectra']) == set(new)
    original = imports(old, 'ClockSpectra')
    groups = {
        'Classification': {'Classification'},
        'Recognition': {'Total'},
        'Erasing bound': {'Eraser'},
        'Four-letter threshold': {'Threshold'},
        'All original imports': original,
        'All original imports plus the earlier identity': original | {'Second'},
    }
    print('Import closures, overlapping rows, excluding the report file')
    rows = []
    for label, roots in groups.items():
        a, b = size(old, closure(old, roots)), size(new, closure(new, roots))
        print(label, a, b, tuple(y-x for x, y in zip(a, b)), sep=' | ')
        rows.append(measured(a, b))
    verify_table('Entry points', rows)


def report(previous):
    old, new = sources(previous), sources(TOPIC)
    groups = {k: v.split() for k, v in GROUPS.items()}
    covered = sum(groups.values(), [])
    assert len(set(covered)) == len(covered)
    all_names = set(old) | set(new)
    rest = all_names - set(covered)
    changes = [name for name in rest if old.get(name) != new.get(name)]
    if changes:
        raise SystemExit('Unexpected source differences outside listed groups: ' + str(changes))
    groups.update({'Unchanged': rest, 'Total': all_names})
    print('Group | before (files, lines, bytes) | after | signed change')
    rows = []
    for name, files in groups.items():
        a, b = size(old, files), size(new, files)
        print(name, a, b, tuple(j-i for i, j in zip(a, b)), sep=' | ')
        rows.append(measured(a, b))
    verify_table('Group', rows)
    compare_imports(old, new)


def article():
    old = (HERE.parent / 'v2' / 'main.tex').read_text(encoding='utf-8')
    new = (HERE / 'main.tex').read_text(encoding='utf-8')

    def blocks(s, env):
        return re.findall(r'\\begin\{' + env + r'\}.*?\\end\{' + env + r'\}', s, re.S)

    assert len(blocks(old, 'theorem')) == 3
    assert blocks(old, 'theorem') == blocks(new, 'theorem')
    assert blocks(old, 'lemma') == blocks(new, 'lemma')[:1]
    assert blocks(old, 'tabular')[0] == blocks(new, 'tabular')[0]
    print('Matched all 3 theorem statements, the interleaving lemma and the seven-space table')

    def between(s, a, b):
        assert s.count(a) == s.count(b) == 1 and s.index(a) < s.index(b)
        part = s[s.index(a):s.index(b)].strip()
        return len(part.encode('utf-8')), len(part.split())

    section = [r'\section{Why the list stops at seven}', r'\section{Recognizing the spectrum}']
    print('Source, in bytes and whitespace-delimited fields')
    rows = []

    def record(label, before, after):
        print(label, before, after)
        rows.append((before[0], after[0]))

    record('All of §3', between(old, *section), between(new, *section))
    prev = between(old, r'\subsection{Excluding period three}', r'\subsection{Sharpness}')
    curr = between(new, r'\subsection{Why period three needs four letters}', r'\begin{corollary}')
    record('Period-three exclusion, including the maximum principle', prev, curr)
    record('Persistent shear', between(old, r'\subsection{Excluding \texorpdfstring',
                                       r'\subsection{Excluding period three}'),
           between(new, r'\subsection{When the shear persists}', r'\subsection{Sharpness}'))

    def measure(content):
        return len(content.encode('utf-8')), len(content.split())

    for name in ('TraceOdd.md', 'irr_proof.md'):
        prev = (HERE.parent / 'v2' / name).read_text(encoding='utf-8')
        curr = (HERE / name).read_text(encoding='utf-8')
        if name == 'TraceOdd.md':
            base, _ = curr.split('## 4. ', 1)
            record('D1 through the original conclusion', measure(prev), measure(base))
        record(name, measure(prev), measure(curr))
        if name == 'irr_proof.md':
            assert prev.count('## 7. ') == curr.count('## 7. ') == 1
            record('Exceptional case in E §7', measure(prev[prev.index('## 7. '):]),
                   measure(curr[curr.index('## 7. '):]))
    verify_table('Source range', rows)


def inventory(edition):
    info = json.loads((edition / 'edition.json').read_text(encoding='utf-8'))['lean']
    return [info['main_theorem'], *info['declarations']]


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--previous', type=Path, help='an already-built original topic tree')
    args = parser.parse_args()
    if not __debug__:
        parser.error('run with assertions enabled')
    article()
    original = REFERENCE.read_text(encoding='utf-8')
    names = [line.split()[0] for line in original.splitlines() if line.startswith('ClockSpectra.')]
    assert len(names) == len(set(names)) == 103
    compare(TOPIC, names, original)
    v2, v3 = inventory(HERE.parent / 'v2'), inventory(HERE)
    assert len(v2) == 34 and v2 == names[:len(v2)] and v3[:len(v2)] == v2
    assert len(set(v3)) == len(v3)
    check(TOPIC, v3)
    print('Checked the v3 inventory of', len(v3), 'names including all', len(v2), 'from v2')
    if args.previous:
        compare(args.previous, names, original)
        report(args.previous)
