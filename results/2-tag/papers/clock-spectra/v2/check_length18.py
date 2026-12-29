"""An exact shortest word for a delayed pulse. Standard library only."""
from itertools import product

P = {'A': 'ABE', 'B': 'AEA', 'E': ''}
W = 'AABAAABAB'
INITIAL = ''.join(z * 2 for z in W)


def step(word, bit):
    return ''.join(P[c] for c in word[bit::2])


def check_clock(initial=INITIAL):
    # States contain the full physical word and the remaining mask, low bit first.
    queue = [(initial, 2)]
    seen = set(queue)
    for word, mask in queue:
        assert len(word) % 2 == mask % 2
        for bit in (0, 1):
            pair = (step(word, bit), mask >> 1)
            if pair not in seen:
                queue.append(pair)
                seen.add(pair)
    return len(queue), max(len(w) for w, _ in queue)


def check_minimum():
    # Each generator is a complete production. Read all six-bit inputs.
    def prefix(word, x):
        out = 0
        for i in range(6):
            bit = (x >> i) & 1
            out |= (bit ^ (len(word) & 1)) << i
            word = step(word, bit)
        return out

    unit = tuple(range(64))
    actions = {c: tuple(prefix(P[c], x) for x in unit) for c in 'AB'}
    target = tuple(x ^ 1 for x in unit)
    hits = []
    tested = 0
    for n in range(10):
        for word in product('AB', repeat=n):
            perm = unit
            for c in word:
                perm = tuple(actions[c][j] for j in perm)
            tested += 1
            if perm == target:
                assert n == 9
                hits.append(''.join(word))
    assert hits == [W, W[::-1]] and tested == 1023
    return tested, hits


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    tested, hits = check_minimum()
    print('Products tested and six-bit hits', tested, hits)
    for u, v in product(hits, repeat=2):
        initial = ''.join(a + b for a, b in zip(u, v))
        states, length = check_clock(initial)
        assert length == 36
        print(initial, 'reachable pairs', states, 'maximum length', length)
