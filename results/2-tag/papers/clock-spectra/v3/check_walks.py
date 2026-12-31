"""Compare the three-walk test with support graphs, raw lengths and Lean."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
from string import ascii_letters, ascii_uppercase
import subprocess

from primitive import (IDENTITY, analyze, divergent, expand, local_laws,
                       parameters, support_graph)
from verify_spectra import next_word
from walks import witnesses


def support(states, rows, terminal):
    edges, splits = support_graph(states, rows, frozenset(terminal))
    return {s for _, s in divergent(edges, splits)}


def check_witnesses(states, rows, terminal, bad):
    n = len(states)

    def before(w, targets):
        goals = set(targets)
        for x in reversed(w):
            goals = {i for i in states if any(j in goals for j in rows[x][i])}
        return goals

    def length(i, w):
        values = {s: int(s in terminal) for s in states}
        for x in reversed(w):
            values = {s: sum(values[t] for t in rows[x][s]) for s in states}
        return values[i]

    for i, (u, p, v, q, w) in bad.items():
        assert max(len(u), len(w)) < n and 0 < len(v) <= n**3
        assert i in before(u, [p]) and q in before(w, terminal) and q in before(v, [q])
        a, b = before(v[1:], [p]), before(v[1:], [q])
        row = rows[v[0]][p]
        assert any(j != k and r in a and s in b
                   for j, r in enumerate(row) for k, s in enumerate(row))
        assert all(length(i, u+v*m+w) >= m for m in range(1, 5))


def compare(states, rows, terminal, verify=True):
    bad = witnesses(states, rows, terminal)
    assert set(bad) == support(states, rows, terminal), (states, rows, terminal)
    if verify:
        check_witnesses(states, rows, terminal, bad)
    return bad


def bits(flags):
    return ''.join('1' if flag else '0' for flag in flags)


def systems(batch):
    states = 'AB'
    samples = [''.join(t) for k in range(3) for t in product(states, repeat=k)]
    counts = Counter()
    for t in product(samples, repeat=4):
        rows = tuple(dict(zip(states, t[x::2])) for x in range(2))
        for flags in product((0, 1), repeat=2):
            terminal = {s for s, v in zip(states, flags) if v}
            bad = compare(states, rows, terminal)
            counts[len(bad)] += 1
            batch.append((','.join([bits(flags), *t]), bits(i not in bad for i in states)))
    assert sum(counts.values()) == 9604
    print('Two-state systems including empty and repeated rows', sorted(counts.items()))
    rng = Random(124831)
    for n in range(3, 10):
        states = range(n)
        for _ in range(100):
            rows = tuple({s: rng.choices(states, k=rng.randrange(4)) for s in states}
                         for _ in (0, 1))
            compare(states, rows, {s for s in states if rng.randrange(2)})
    print('700 further systems on three to nine states passed')


def tables(batch):
    counts = Counter()
    for k in (1, 2, 3):
        alphabet = 'ABC'[:k]
        words = [''.join(u) for n in range(4) for u in product(alphabet, repeat=n)]
        for t in product(words, repeat=k):
            P = dict(zip(alphabet, t))
            tokens, laws = local_laws(P)
            answers = set()
            for law in sorted(laws):
                states, rows = expand(P, tokens, *law)
                terminal = {s for s in states if P[s[0]]}
                bad = compare(states, rows, terminal, verify=False)
                result = bits((i, IDENTITY) not in bad for i in alphabet)
                answers.add(result)
                batch.append((','.join([bits(law), *t]), result))
                counts['laws'] += 1
            assert len(answers) <= 1
            counts['tables'] += bool(laws)
    assert counts == {'tables': 3717, 'laws': 16702}, counts
    print('All local laws at cap three', dict(counts))


def examples(batch):
    # Test the actual physical words gleaned from the access and growth paths.
    tests = [
        dict(A='AAAA'), dict(A='AEBE', B='BB', E=''),
        dict(A='ABAE', B='EEEE', E=''), dict(A='B', B='CCE', C='AAAAE', D='BBZZ', E='', Z='ZZZZ'),
        dict(A='BB', B='CCE', C='AAE', E=''),
    ]
    for P in tests:
        tokens, sigma = parameters(P)
        states, rows = expand(P, tokens, sigma)
        terminal = {s for s in states if P[s[0]]}
        bad = compare(states, rows, terminal)
        for i in P:
            if (i, IDENTITY) in bad:
                u, _, v, _, w = bad[i, IDENTITY]
                # Raw words can double at every bit of a repeated block.
                for m in (*range(1, 10), 100):
                    history = u+v*m+w
                    lengths = {s: len(P[s[0]]) for s in states}
                    for x in reversed(history):
                        lengths = {s: sum(lengths[t] for t in rows[x][s]) for s in states}
                    assert lengths[i, IDENTITY] >= m
                    if m <= 3:
                        word = P[i]
                        for x in history:
                            assert len(word) <= 65536
                            word = next_word(P, word, x)
                        assert len(word) == lengths[i, IDENTITY]
        alphabet = ''.join(P)
        rule = str.maketrans(alphabet, ascii_uppercase[:len(P)])
        batch.append((','.join([bits((sigma, 1, 1)), *(s.translate(rule) for s in P.values())]),
                      bits((i, IDENTITY) not in bad for i in P)))
    # A bounded chain records all m input bits in the support. The last
    # letter has a real split so even a test for absence of branching fails.
    for m in (8, 40):
        P = dict(E='', C='CC')
        chain = ''.join(i for i in ascii_letters if i not in 'ECB')[:m]
        for j, i in enumerate(chain):
            P[i] = 'EC' if j == 0 else chain[j-1]*2
        P['B'] = 'CE'+chain[-1]+'E'
        states, rows = expand(P, *parameters(P))
        terminal = frozenset(s for s in states if P[s[0]])
        assert support_graph(states, rows, terminal, limit=len(states)) is None
        assert analyze(P) == (P.keys(), {'000': 0, '100': 1})
        if m == 8:
            masks = set()
            for w in product((0, 1), repeat=m):
                lengths = {s: len(row) for s, row in P.items()}
                for x in reversed(w):
                    lengths = {s: sum(lengths[t] for t in row[x::2]) for s, row in P.items()}
                pattern = bits(lengths[s] for s in chain)
                assert pattern == bits(w)
                masks.add(pattern)
            assert len(masks) == 2**m
        P['Z'] = 'ZZZZ'
        assert analyze(P) == (P.keys()-{'Z'}, {'000': 0, '100': 1})
    print('Checked physical growth witnesses and bounded chains with 8 and 40 recorded bits')


def lean(batch):
    root = Path(__file__).resolve().parent
    result = subprocess.run(['lake', 'env', 'lean', '--run', str(root / 'dump_walks.lean')],
                            cwd=root.parents[2], input=''.join(line+'\n' for line, _ in batch),
                            stdout=subprocess.PIPE, text=True)
    if result.returncode:
        raise RuntimeError(result.stdout[-4000:])
    actual = result.stdout.splitlines()
    assert len(actual) == len(batch), (len(actual), len(batch))
    for (line, expected), answer in zip(batch, actual):
        assert expected == answer, (line, expected, answer)
    print('Lean and Python agree on all', len(batch), 'queries and',
          sum(map(len, actual)), 'individual state decisions')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true', help='run the compiled Lean tests too')
    args = parser.parse_args()
    if not __debug__:
        parser.error('run with assertions enabled')
    batch = []
    systems(batch)
    tables(batch)
    examples(batch)
    if args.lean:
        lean(batch)
