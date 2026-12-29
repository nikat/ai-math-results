"""Compare the interval procedure with the eraser classifier and certify costs."""
from collections import Counter
from itertools import product
from eraser import decide, profile, proves, step, SUFFIX
from sandwich import solve, witness

def minimum(rows, target):
    # Rule out shorter products by finding two inputs with different flip
    # sequences or an incorrect bit. No failed search is used as evidence.
    for n in range(10):
        for letters in product('AB', repeat=n):
            w = ''.join(letters)
            depth = 0
            states = {w}
            while depth < 6:
                nxt = set()
                for z, i in product(states, (0, 1)):
                    a, b = step(rows, z, i)
                    if b ^ i != ((target >> depth) & 1):
                        break
                    nxt.add(a)
                else:
                    states = nxt
                    depth += 1
                    continue
                break
            if depth == 6:
                if proves(rows, w, target & 31):
                    return w
                raise AssertionError(('need a longer exclusion', rows, target, w))
    raise AssertionError(('no witness', rows, target))

def extend(v):
    # Unique extension to six bits of an allowed four-bit suffix.
    return v | ((v & 12) << 2) if v >= 4 else v

def run():
    classes, old, costs = Counter(), Counter(), Counter()
    entries = []
    maxima = [0]*4
    W = [''.join(s) for i in range(4) for s in product('ABE', repeat=i)]
    for x, y in product(W, repeat=2):
        p = dict(A=x, B=y, E='')
        k, reason = decide(p)
        classes[k] += 1
        assert decide({'B': y, 'E': '', 'A': x})[0] == k
        words = {}
        for v in sorted(SUFFIX[k] - {0}):
            w = minimum(profile(x, y), extend(v))
            words[v] = w
            physical = ''.join(z*2 for z in w)
            assert witness(p, physical, 1000) == v*2
            costs[len(w)] += 1
            for cap in range(max(len(x), len(y)), 4):
                maxima[cap] = max(maxima[cap], len(w))
        ans, _ = solve(p)
        assert k in ans, (p, k, ans)
        if len(ans) > 1:
            old[k] += 1
            entries.append((x, y, '/'.join(ans), k, reason, words.get(1, '-')))
    assert maxima == [0, 3, 4, 9]
    assert classes == dict(II=1062, III=256, IV=156, V=70, VI=52, VII=4)
    assert old == dict(II=44, III=12)
    assert costs == {1: 582, 2: 102, 3: 78, 4: 24, 9: 4}
    print('Maximum minimum product costs at caps 0 through 3', maxima)
    print('All 1600 tables', dict(sorted(classes.items())))
    print('Previously unresolved', dict(sorted(old.items())))
    print('Minimum product lengths for nonzero suffixes', dict(sorted(costs.items())))
    print('A\tB\tPrevious candidates\tSpectrum\tProof\tPulse product')
    for entry in entries:
        print(*entry, sep='\t')

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    run()
