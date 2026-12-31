"""Compare the finite Lean and Python decisions. Run after lake build ClockSpectra."""
from collections import Counter, defaultdict
from pathlib import Path
import subprocess

from check_counts import positive_word
from check_eraser import profiles
from check_growth import SHORT_CASES
from eraser import coupled
from growth import physical_copies
from irr_classify import canonical, decide, pump, representatives, signed_certificate

ROOT = Path(__file__).resolve().parent


def row(s):
    r, a, b = s.split(',')
    return int(r), a, b


def tables(reps):
    """Restore both orders of tied weights before comparing the 371 tables."""
    result = {}
    for weights, t in reps:
        label = canonical(t)[0]
        result[t] = label
        if len(set(weights)) == 2:
            pair = 'AB' if weights[0] == weights[1] else 'BC'
            tr = str.maketrans(pair, pair[::-1])
            P = dict(zip('ABC', t))
            other = tuple(P[i].translate(tr) for i in 'ABC'.translate(tr))
            result[other] = label
    return result


def compare(output):
    data = defaultdict(list)
    for line in output.splitlines():
        kind, *fields = line.split()
        data[kind].append(fields)
    assert {k: len(v) for k, v in data.items()} == {
        'ledger': 238, 'table': 371, 'trail': 88, 'copies': 8, 'signed': 13,
        'short': 7, 'orbit': 308, 'profile': 388, 'positive': 1}
    assert data['positive'] == [[positive_word()]]
    print('Identical exceptional positive word of length', len(positive_word()))
    reps = list(representatives())
    answers = {t: canonical(t)[0] for _, t in reps}
    ledger = {tuple(t.split(',')): c for t, c in data['ledger']}
    assert answers == ledger and len(answers) == 238
    cases = {tuple(t.split(',')): c for t, c in data['table']}
    assert cases == tables(reps) and len(cases) == 371
    for t, c in cases.items():
        assert decide(dict(zip('ABC', t)))[0] == c
    print('Identical labels for all 238 representatives and 371 ordered tables')

    for key, reason in [('trail', 'growth'), ('copies', 'pair growth'), ('signed', 'even relations')]:
        keys = {tuple(t.split(',')) for t, *_ in data[key]}
        assert keys == {t for _, t in reps if canonical(t)[1] == reason}
    for t, rev, w, p, n in data['trail']:
        P = dict(zip('ABC', t.split(',')))
        result = pump(P)
        assert (not result) == (rev == 'true')
        if not result:
            result = pump({i: v[::-1] for i, v in P.items()})
        assert (w, p, int(n)) == (result[0], result[1], len(result[2][0]))
    for t, w, p, m, n in data['copies']:
        assert physical_copies(dict(zip('ABC', t.split(',')))) == (w, p, int(m), int(n))
    print('Identical 88 trail witnesses and 8 copy witnesses')
    assert {tuple(t.split(',')) for t, _ in data['short']} == set(SHORT_CASES)
    states = defaultdict(dict)
    for t, c, nodes in data['orbit']:
        U = tuple(sorted('' if p == '_' else p for p in nodes.split(',')))
        assert U not in states[t] and c in ('true', 'false')
        states[t][U] = int(c == 'true')
    assert len(states) == 20
    for t, mask in data['signed'] + data['short']:
        S, colors = signed_certificate(dict(zip('ABC', t.split(','))))
        assert int(mask) == sum(1 << (2**len(p)-1+int('0'+p[::-1], 2)) for p in S)
        assert colors == states[t]
    print('Identical 13 + 7 signed seeds and all 308 colored states')

    expected = {rows: coupled(rows) for _, rows in profiles()}
    routes, seen = Counter(), set()
    for a, b, label, route in data['profile']:
        rows = row(a), row(b)
        c, why = expected[rows]
        assert label == c and rows not in seen
        assert (route == 'copies') == (why in ('doubling', 'alternating powers'))
        assert (route == 'trail') == (why == 'three-bit growth')
        routes[route] += 1
        seen.add(rows)
    assert seen == expected.keys()
    assert routes == {'parity': 139, 'affine': 8, 'lookup': 197, 'copies': 40, 'trail': 4}
    print('Identical labels and growth allocation on all 388 critical eraser profiles')
    print('Lean profile paths', dict(sorted(routes.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    topic = ROOT.parents[2]
    if not (topic / 'lean' / 'ClockSpectra.lean').exists():
        raise SystemExit('Run this optional check in the full topic with the accompanying Lean sources.')
    run = subprocess.run(['lake', 'env', 'lean', '--run', str(ROOT / 'dump_checks.lean')],
                         cwd=topic, stdout=subprocess.PIPE, text=True, check=True)
    compare(run.stdout)
