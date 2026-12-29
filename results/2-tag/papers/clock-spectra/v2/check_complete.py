"""Regression checks against finite closures of actual input words."""
from collections import Counter
from itertools import product
from clock_decide import decide
from sandwich import classes, witness


def run():
    alphabet = 'ABC'
    words = [''.join(w) for n in range(4) for w in product(alphabet, repeat=n)]
    attempts, successes = 0, 0
    counts = Counter()
    for rules in product(words, repeat=3):
        table = dict(zip(alphabet, rules))
        answer, route = decide(table)
        assert answer in classes
        if route == 'structural' or route == 'eraser':
            continue
        reverse = {k: v[::-1] for k, v in table.items()}
        assert decide(reverse)[0] == answer, (table, reverse)
        seen = {0}
        for w in words[1:]:
            attempts += 1
            mask = witness(table, w, 100)
            if mask is not None:
                successes += 1
                assert mask in classes[answer], (table, w, answer, mask)
                seen |= {u ^ mask for u in seen}
        counts[answer, 'all' if seen == classes[answer] else 'partial'] += 1
    print('Tables', sum(counts.values()))
    print('Initial words tested', attempts)
    print('Completed certificates', successes)
    for k in classes:
        print(k, counts[k, 'all'], counts[k, 'partial'])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    run()
